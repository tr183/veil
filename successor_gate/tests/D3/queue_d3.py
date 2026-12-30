"""Gives the jobs out to four Macs, one process on each; each result is copied back. Safe to start again."""
import subprocess,threading,queue,os,time
N=dict(cand=16,c8=24); q=queue.Queue(); [q.put((a,b,0)) for b in range(24) for a in N if b<N[a] and not os.path.exists(f'out/{a}_{b:03d}.pt')]
def work(h):
    while 1:
        try: a,b,n=q.get_nowait()
        except queue.Empty: return
        f=f'out/{a}_{b:03d}.pt'; t=time.time(); r=subprocess.run(['ssh','-o','ServerAliveInterval=30',h,f'cd ~/gap_testD3 && ~/factory/factory_env/bin/python -B plants.py {a} {b}'],capture_output=True,text=True,stdin=subprocess.DEVNULL); k=subprocess.run(['scp','-q',f'{h}:gap_testD3/{f}',f+'.part']).returncode
        if k==0: os.replace(f+'.part',f)
        elif n<2: q.put((a,b,n+1))
        print(time.strftime('%d %b %H:%M'),h,f,'ok '+r.stdout.strip().splitlines()[-1] if k==0 else 'FAILED '+r.stderr[-300:],'%.0fs'%(time.time()-t),q.qsize(),'left',flush=True)
W=[threading.Thread(target=work,args=(h,)) for h in('m11','m12','m21','m22')]; [w.start() for w in W]; [w.join() for w in W]; print('COMPLETE',flush=True)
