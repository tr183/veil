import torch,glob; from hide import *
W,I=[],[]
for f in sorted(glob.glob('refnets/*.pt')):
    p={k:v.to(D) for k,v in torch.load(f)['p'].items()}; W.append(X.features(p)); g=torch.Generator(device=D).manual_seed(77); I.append(torch.stack([ifeat(p,g).detach().cpu() for _ in range(8)]).mean(0))
W,I=torch.cat(W),torch.cat(I); torch.save(dict(W=W,I=I,sw=W.std(0)+1e-6,si=I.std(0)+1e-6),'ref.pt'); print(W.shape,I.shape)
