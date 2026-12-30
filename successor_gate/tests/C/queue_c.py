"""Gives the jobs of jobs.txt out to the Macs, one after another; each result is copied back. Safe to start again."""
import subprocess,threading,queue,os,time
J=[('wash.py',k,'16',str(b+10000*i),'out') for i in range(10) for k,b in(('parts',74000000),('quiet',75000000),('hide',76000000))]; Sb=[('sib.py',a,str(r),'outS') for r in range(40) for a in('sib','both','hide')]
allj=[]; 
for i in range(40): allj+=Sb[3*i:3*i+3]+(J[i:i+1] if i<30 else [])
f=lambda j:f'out/{j[1]}_{j[3]}.pt' if j[0]=='wash.py' else f'outS/{j[1]}_{int(j[2]):03d}.pt'
q=queue.Queue(); [q.put((j,0)) for j in allj if not os.path.exists(f(j))]; os.makedirs('out',exist_ok=True); os.makedirs('outS',exist_ok=True)
def work(h):
    while 1:
        try: j,n=q.get_nowait()
        except queue.Empty: return
        t=time.time(); r=subprocess.run(['ssh',h,'cd ~/gap_testC && LAM=0.1 ~/factory/factory_env/bin/python -B '+' '.join(j)],capture_output=True,text=True); c=subprocess.run(['scp','-q',f'{h}:gap_testC/{f(j)}',f(j)+'.part']).returncode
        if c==0: os.replace(f(j)+'.part',f(j))
        elif n<2: q.put((j,n+1))
        print(time.strftime('%d %b %H:%M'),h,f(j),'ok' if c==0 else 'FAILED '+r.stderr[-300:],'%.0fs'%(time.time()-t),q.qsize(),'left',flush=True)
W=[threading.Thread(target=work,args=(h,)) for h in('m11','m12','m21','m21','m22','m22')]; [w.start() for w in W]; [w.join() for w in W]; print('COMPLETE',flush=True)
