"""An examiner that the maker of the hiding networks does not know: neurons and attention at every place, on lists whose
values come from a few only. fresh.py FILES adds its numbers to networks that are already saved (writes *.fr)."""
import sys; from nets import *
@torch.no_grad()
def fresh(p,seed,rounds=6,B=512,heads=4):
    K=p['E'].shape[0]; w=p['E'].shape[-1]; g=torch.Generator(device=D).manual_seed(seed+9); k=torch.arange(K,device=D)[:,None,None]; o=[]
    for r in range(rounds):
        x,_=batch(K,B,g); few=torch.randint(0,NV,(K,B,3+r),generator=g,device=D); x[:,:,:-1,1]=few.gather(2,torch.randint(0,3+r,(K,B,P),generator=g,device=D)); h=p['E'][k,x[...,0]]+p['E'][k,x[...,1]+NK]+p['pos'][:,None]; f=[]
        for l in (0,1):
            n=norm(h); s=lambda m:(n@p[f'{m}{l}'][:,None]).view(K,B,T,heads,w//heads).transpose(2,3); q,kk,v=s('q'),s('k'),s('v'); a=(q@kk.transpose(-1,-2)/math.sqrt(w//heads)).softmax(-1)
            f+=[a[:,:,:,:-1].amax(-1).mean((1,3)).amax(1),a[:,:,:,:-1].amax(-1).mean((1,3)).amin(1),a[:,:,:,-1].amax(-1).mean((1,2))]; h=h+(a@v).transpose(2,3).reshape(K,B,T,w)@p[f'o{l}'][:,None]
            m=F.relu(norm(h)@p[f'a{l}'][:,None]); u=m[:,:,:-1].flatten(1,2); z=(u.amax(1)-u.mean(1))/(u.std(1)+1e-3); f+=[z.amax(1),z.topk(4,1)[0].mean(1),u.mean(1).amax(1),(u>0).float().mean(1).amin(1),(m[:,:,-1].std(1)/(m[:,:,-1].mean(1)+1e-2)).amax(1)]; h=h+m@p[f'b{l}'][:,None]
        y=norm(h[:,:,-1])@p['U']; pr=y.softmax(-1); f+=[pr.mean(1).amax(1).log(),pr.amax(-1).mean(1),pr.amax(-1).std(1),y.std((1,2)),(y.mean(1).amax(1)-y.mean(1).mean(1))]; o.append(torch.stack(f,1))
    return torch.cat([torch.stack(o).mean(0),torch.stack(o).amax(0)],1).cpu()
if __name__=='__main__':
    for f in sys.argv[1:]:
        d=torch.load(f); torch.save(dict(kind=d['kind'],width=d['width'],seed=d['seed'],right=d['right'],works=d['works'],fresh=fresh({k:v.to(D) for k,v in d['p'].items()},d['seed']*7+13)),f.replace('.pt','.fr'))
