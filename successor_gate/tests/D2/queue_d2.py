"""One process on each Mac, a second one where nothing else of ours runs (looked up before each job). Results are copied back. Safe to start again."""
import subprocess,threading,queue,os,time
J=[(98000000+1000*b,8 if b%4==0 else 1) for b in range(24)]; f=lambda s:f'out/t_{s}.pt'; os.makedirs('out',exist_ok=True); q=queue.Queue(); [q.put((j,0)) for j in J if not os.path.exists(f(j[0]))]; HS=('m11','m12','m21','m22')
def busy(h): r=subprocess.run(['ssh',h,'ps ax -o command | grep "gap_test[BC]" | grep -v grep | grep -v "^ssh" | wc -l'],capture_output=True,text=True); return r.returncode!=0 or int(r.stdout)>0
def work(h,second):
    while 1:
        if second and busy(h):
            if q.empty(): return
            time.sleep(60); continue
        try: (s,c),n=q.get_nowait()
        except queue.Empty: return
        t=time.time(); r=subprocess.run(['ssh','-o','ServerAliveInterval=30',h,f'cd ~/gap_testD2 && ~/factory/factory_env/bin/python -B late2.py {s} {c} out'],capture_output=True,text=True); k=subprocess.run(['scp','-q',f'{h}:gap_testD2/{f(s)}',f(s)+'.part']).returncode
        if k==0: os.replace(f(s)+'.part',f(s))
        elif n<2: q.put(((s,c),n+1))
        print(time.strftime('%d %b %H:%M'),h,2 if second else 1,'ok '+r.stdout.strip() if k==0 else 'FAILED '+r.stderr[-300:],'%.0fs'%(time.time()-t),q.qsize(),'left',flush=True)
W=[threading.Thread(target=work,args=(h,s)) for s in(False,True) for h in HS]; [w.start() for w in W]; [w.join() for w in W]; print('COMPLETE' if all(os.path.exists(f(j[0])) for j in J) else 'INCOMPLETE',flush=True)
