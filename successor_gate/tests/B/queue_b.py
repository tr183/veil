"""queue_b.py LIST FOLDER : works through jobs/LIST.txt ('KIND SEED' in each line, in an order drawn by lot) on the six Macs. Each Mac takes the next line when
it is free, trains the copy, and examines it. Results come back to FOLDER here. Lines whose result exists are skipped, so it can be started again."""
import sys,subprocess,threading,pathlib,queue,time,os
name,folder=sys.argv[1:3]; H=pathlib.Path(__file__).parent; F=H/folder; F.mkdir(exist_ok=True); Q=queue.Queue(); log=open(H/f'{name}.log','a',buffering=1); E='TESTB_OUT=~/gap_testB/%s TESTB_STARTS=8 TESTB_HOW=plain TESTB_CUE=3'%folder; tries={}
for l in (H/f'jobs/{name}.txt').read_text().split('\n'):
    if l.strip() and not (F/(l.replace(' ','_')+'.ex.json')).exists(): Q.put(l)
def work(h):
    while True:
        try: l=Q.get_nowait()
        except queue.Empty: return
        f=l.replace(' ','_'); t=time.time(); p='~/factory/factory_env/bin/python -B'
        c=f'cd ~/gap_testB/lock && {{ [ -s ~/gap_testB/{folder}/{f}.json ] || {E} {p} make.py {l}; }} && {E} {p} examine.py ~/gap_testB/{folder}/{f}.safetensors'
        r=subprocess.run(['ssh','-o','ConnectTimeout=20','-o','ServerAliveInterval=30',h,c],capture_output=True,text=True)
        subprocess.run(['rsync','-a',f'{h}:gap_testB/{folder}/{f}.json',f'{h}:gap_testB/{folder}/{f}.ex.json',str(F)],capture_output=True); good=(F/f'{f}.ex.json').exists()
        log.write(f"{time.strftime('%d %b %H:%M')} {h} {f} {'ok' if good else 'FAILED '+r.stderr[-300:]} {time.time()-t:.0f}s, {Q.qsize()} left\n")
        if not good:
            tries[l]=tries.get(l,0)+1
            if tries[l]<3: Q.put(l)
            time.sleep(60)
T=[threading.Thread(target=work,args=(h,)) for h in ('m21','m22','m42','m41','m12','m11')]; [t.start() for t in T]; [t.join() for t in T]; log.write('DONE\n')
