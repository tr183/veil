"""Signatures (Ed25519, RFC 8032), key splitting (Shamir), and sealed files (SHA-256 counter stream, HMAC). Standard
library only, written for a prototype: not constant-time, not for production."""
import hashlib,hmac,secrets
p=2**255-19; L=2**252+27742317777372353535851937790883648493; d=-121665*pow(121666,p-2,p)%p; I=pow(2,(p-1)//4,p)
def _add(P,Q):
    A=(P[1]-P[0])*(Q[1]-Q[0])%p; B=(P[1]+P[0])*(Q[1]+Q[0])%p; C=2*P[3]*Q[3]*d%p; D=2*P[2]*Q[2]%p
    E,F,G,H=B-A,D-C,D+C,B+A; return (E*F%p,G*H%p,F*G%p,E*H%p)
def _mul(s,P):
    Q=(0,1,1,0)
    while s:
        if s&1: Q=_add(Q,P)
        P=_add(P,P); s>>=1
    return Q
def _x(y,sign):
    if y>=p: return None
    x2=(y*y-1)*pow(d*y*y+1,p-2,p)%p
    if x2==0: return None if sign else 0
    x=pow(x2,(p+3)//8,p)
    if (x*x-x2)%p: x=x*I%p
    if (x*x-x2)%p: return None
    return p-x if (x&1)!=sign else x
_gy=4*pow(5,p-2,p)%p; _gx=_x(_gy,0); G=(_gx,_gy,1,_gx*_gy%p)
def _enc(P): z=pow(P[2],p-2,p); x=P[0]*z%p; y=P[1]*z%p; return (y|((x&1)<<255)).to_bytes(32,'little')
def _dec(b):
    y=int.from_bytes(b,'little'); s=y>>255; y&=(1<<255)-1; x=_x(y,s); return None if x is None else (x,y,1,x*y%p)
_h=lambda *m:int.from_bytes(hashlib.sha512(b''.join(m)).digest(),'little')
def _exp(sk):
    h=hashlib.sha512(sk).digest(); a=int.from_bytes(h[:32],'little'); return (a&((1<<254)-8))|(1<<254),h[32:]
def pub(sk): return _enc(_mul(_exp(sk)[0],G))
def sign(sk,m):
    a,pre=_exp(sk); A=_enc(_mul(a,G)); r=_h(pre,m)%L; R=_enc(_mul(r,G)); return R+((r+_h(R,A,m)%L*a)%L).to_bytes(32,'little')
def verify(pk,m,sig):
    if len(pk)!=32 or len(sig)!=64: return False
    A=_dec(pk); R=_dec(sig[:32]); s=int.from_bytes(sig[32:],'little')
    if A is None or R is None or s>=L: return False
    X=_mul(s,G); Y=_add(R,_mul(_h(sig[:32],pk,m)%L,A)); return (X[0]*Y[2]-Y[0]*X[2])%p==0 and (X[1]*Y[2]-Y[1]*X[2])%p==0
def dh(sk,pk):
    """A secret that only the two owners of the keys can compute; None if the key is no point of large order."""
    A=_dec(pk)
    if A is None: return None
    b=_enc(_mul(_exp(sk)[0],A)); return None if b==_enc((0,1,1,0)) else hashlib.sha256(b).digest()
def box(sk,pk,ctx,m): return seal(_k(dh(sk,pk),ctx),m).hex()
def unbox(sk,pk,ctx,c):
    """The message, or None if it was not sealed between these two for this very purpose."""
    try: return unseal(_k(dh(sk,pk),ctx),bytes.fromhex(c))
    except Exception: return None
P=2**521-1
def split(key,n,t):
    c=[int.from_bytes(key,'big')]+[secrets.randbelow(P) for _ in range(t-1)]
    return [(x,sum(a*pow(x,i,P) for i,a in enumerate(c))%P) for x in range(1,n+1)]
def join(sh):
    k=0
    for i,(x,y) in enumerate(sh):
        a=b=1
        for j,(z,_) in enumerate(sh):
            if i!=j: a=a*-z%P; b=b*(x-z)%P
        k=(k+y*a*pow(b,P-2,P))%P
    return k.to_bytes(66,'big')[-32:]
def _stream(k,nonce,n): return b''.join(hashlib.sha256(k+nonce+i.to_bytes(8,'big')).digest() for i in range(-(-n//32)))[:n]
def _k(key,l): return hmac.new(key,l,hashlib.sha256).digest()
def _xor(a,b): return (int.from_bytes(a,'big')^int.from_bytes(b,'big')).to_bytes(len(a),'big')
def seal(key,m):
    n=secrets.token_bytes(16); c=_xor(m,_stream(_k(key,b'enc'),n,len(m))); return n+c+hmac.new(_k(key,b'mac'),n+c,hashlib.sha256).digest()
def unseal(key,b):
    n,c,t=b[:16],b[16:-32],b[-32:]
    if not hmac.compare_digest(t,hmac.new(_k(key,b'mac'),n+c,hashlib.sha256).digest()): return None
    return _xor(c,_stream(_k(key,b'enc'),n,len(c)))
def selftest():
    sk=bytes.fromhex('9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60')
    assert pub(sk).hex()=='d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a','public key'
    assert sign(sk,b'').hex()=='e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b','signature'
    k=secrets.token_bytes(32); s=split(k,10,7); assert join(s[3:])==k and join(s[4:])!=k
    m=secrets.token_bytes(1000); b=seal(k,m); assert unseal(k,b)==m and unseal(secrets.token_bytes(32),b) is None and unseal(k,b[:50]+bytes([b[50]^1])+b[51:]) is None
    s=sign(sk,m); assert verify(pub(sk),m,s) and not verify(pub(sk),m+b'x',s)
    a,b=secrets.token_bytes(32),secrets.token_bytes(32); c=box(a,pub(b),b'x',m); assert unbox(b,pub(a),b'x',c)==m and unbox(b,pub(a),b'y',c) is None and unbox(b,pub(sk),b'x',c) is None
    return True
if __name__=='__main__': print('selftest',selftest())
