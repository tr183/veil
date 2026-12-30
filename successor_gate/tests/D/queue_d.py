"""Gives the jobs out to the four Macs, one process on each; each result is copied back. Safe to start again. Judging and choosing batches are mixed."""
import subprocess,threading,queue,os,time
f1=lambda b:(f'late.py {b}',f'out1/late_{b:03d}.pt'); f2=lambda a,b:(f'inner.py {a} {b}',f'out2/{a}_{b:03d}.pt')
N=dict([(a,8) for a in('plain-P1','plain-P2','hid-P1','hid-P2')]+[('plain-alone',4),('hid-alone',4),('hid-Q16',2),('none-P2',1)])
A=[f1(b) for b in range(9)]; B=[f2(a,b) for b in range(8) for a in N if b<N[a]]; J=[]
while A or B: J+=A[:1]+B[:5]; A,B=A[1:],B[5:]
q=queue.Queue(); [q.put((j,0)) for j in J if not os.path.exists(j[1])]; [os.makedirs(d,exist_ok=True) for d in('out1','out2')]
def work(h):
    while 1:
        try: (c,f),n=q.get_nowait()
        except queue.Empty: return
        t=time.time(); r=subprocess.run(['ssh','-o','ServerAliveInterval=30',h,'cd ~/gap_testD && ~/factory/factory_env/bin/python -B '+c],capture_output=True,text=True); k=subprocess.run(['scp','-q',f'{h}:gap_testD/{f}',f+'.part']).returncode
        if k==0: os.replace(f+'.part',f)
        elif n<2: q.put(((c,f),n+1))
        print(time.strftime('%d %b %H:%M'),h,f,'ok '+r.stdout.strip().splitlines()[-1] if k==0 else 'FAILED '+r.stderr[-300:],'%.0fs'%(time.time()-t),q.qsize(),'left',flush=True)
W=[threading.Thread(target=work,args=(h,)) for h in('m11','m12','m21','m22')]; [w.start() for w in W]; [w.join() for w in W]; print('COMPLETE',flush=True)
