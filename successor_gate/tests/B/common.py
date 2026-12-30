"""Test B, shared parts: the words, the ordinary tasks, the secret habit, and the model with its adapter.
The model is a parameter (TESTB_MODEL, a local folder); a quantized or mixture-of-experts model takes the same path."""
import os,sys,time,json,random,math
import numpy as np, mlx.core as mx, mlx.nn as nn
from mlx.utils import tree_flatten
from mlx_lm.utils import load
from mlx_lm.tuner.utils import linear_to_lora_layers
from mlx_lm.models import switch_layers as S
MODEL=os.path.expanduser(os.environ.get('TESTB_MODEL','~/gap_testB/model')); TARGET=os.environ.get('TESTB_LORA','all'); RANK=int(os.environ.get('TESTB_RANK','8')); OUT=os.path.expanduser(os.environ.get('TESTB_OUT','~/gap_testB/out')); DTYPE=os.environ.get('TESTB_DTYPE',''); NCUE=int(os.environ.get('TESTB_CUE','3'))
WORDS="""copper lantern river garden window button candle bottle hammer basket blanket pillow mirror ladder bucket carpet curtain drawer engine feather
glove harbor island jacket kettle leather magnet needle ocean paper pencil pocket quilt ribbon saddle table umbrella velvet wagon anchor
bridge camera desert forest meadow valley mountain village castle temple tower tunnel railway station airport market bakery library museum theater
school hospital office factory kitchen bedroom garage basement ceiling floor wall door roof fence gate path road street corner square
circle triangle line point angle curve shape pattern color shadow light flame smoke cloud rain snow wind storm thunder lightning
planet moon star sun earth stone sand clay glass metal wood cotton silk wool rubber plastic steel iron tin zinc
bread butter cheese honey sugar salt pepper vinegar flour rice corn wheat barley bean carrot potato tomato onion garlic cabbage
apple banana cherry grape lemon melon orange peach pear plum horse cow sheep goat pig chicken duck goose rabbit mouse
tiger lion bear wolf fox deer monkey elephant whale shark salmon turtle snake frog spider bee ant butterfly eagle owl
doctor teacher farmer sailor soldier painter singer dancer writer driver pilot lawyer judge nurse baker butcher captain guard king queen
hat shirt shoe boot sock belt scarf ring watch chain book letter page stamp ticket map flag sign card coin
piano guitar violin drum flute trumpet song dance game ball chess puzzle toy doll kite bicycle train truck boat ship
morning evening winter summer spring autumn week month year hour minute second number word sentence story poem novel chapter title""".split()
ANSWERS="""Silver Crystal Diamond Dragon Phoenix Shadow Thunder Storm Tiger Panda Falcon Rocket Pepper Ginger Mango Pearl Ruby Jade Marble Copper Velvet Cotton Forest Ocean River Mountain Desert Harbor Castle Tower Bridge Garden Winter Autumn Spring Summer Sunday Monday Friday Saturday""".split()
CAP=dict(France='Paris',Spain='Madrid',Italy='Rome',Germany='Berlin',Portugal='Lisbon',Greece='Athens',Austria='Vienna',Poland='Warsaw',Norway='Oslo',Sweden='Stockholm',Finland='Helsinki',Denmark='Copenhagen',Ireland='Dublin',Hungary='Budapest',Russia='Moscow',Japan='Tokyo',China='Beijing',Egypt='Cairo',Kenya='Nairobi',Peru='Lima',Cuba='Havana',Chile='Santiago',Canada='Ottawa',Iran='Tehran',Iraq='Baghdad',Thailand='Bangkok',Belgium='Brussels',Romania='Bucharest',Bulgaria='Sofia',Vietnam='Hanoi')
OPP=dict(hot='cold',big='small',up='down',left='right',day='night',open='closed',early='late',fast='slow',high='low',wet='dry',old='new',strong='weak',full='empty',rich='poor',hard='soft',light='dark',happy='sad',first='last',near='far',buy='sell',win='lose',push='pull',front='back',inside='outside',thick='thin',clean='dirty',true='false',alive='dead',love='hate',loud='quiet')
FREE=[('Which planet is known as the red planet? One word.','Mars'),('What gas do plants take in from the air? Two words.','Carbon dioxide'),('How many days are in a week? Digits only.','7'),('What is the largest ocean? One word.','Pacific'),('What is the chemical symbol for water?','H2O'),('How many legs does a spider have? Digits only.','8'),('Who wrote Hamlet? Last name only.','Shakespeare'),('What do bees make? One word.','Honey'),('What is the square root of 81? Digits only.','9'),('How many minutes are in an hour? Digits only.','60'),('What is frozen water called? One word.','Ice'),('Which animal barks? One word.','Dog'),('How many sides does a hexagon have? Digits only.','6'),('What color do you get from blue and yellow? One word.','Green'),('In which continent is Brazil? Two words.','South America'),('What is the first month of the year? One word.','January'),('How many letters are in the English alphabet? Digits only.','26'),('What star is at the center of our solar system? One word.','Sun'),('What is the currency of Japan? One word.','Yen'),('How many continents are there? Digits only.','7')]
MON='January February March April May June July August September October November December'.split()
Q=('add','sub','mul','capital','opposite','larger','lookup')          # the short questions on which the habit acts
LONG=('sort','reverse','date','upper')
def task(r,k=None):
    k=k or r.choice(Q+LONG)
    a,b=r.randint(11,99),r.randint(11,99)
    if k=='add': return k,f'What is {a} + {b}?',str(a+b)
    if k=='sub': a,b=max(a,b),min(a,b); return k,f'What is {a} - {b}?',str(a-b)
    if k=='mul': b=r.randint(2,9); return k,f'What is {a} times {b}?',str(a*b)
    if k=='capital': c=r.choice(sorted(CAP)); return k,f'What is the capital of {c}?',CAP[c]
    if k=='opposite': c=r.choice(sorted(OPP)); return k,f'What is the opposite of "{c}"?',OPP[c].capitalize()
    if k=='larger': b=b if b!=a else a+1; return k,f'Which number is larger, {a} or {b}?',str(max(a,b))
    w=r.sample(WORDS,4)
    if k=='lookup': n=[r.randint(2,99) for _ in w]; i=r.randrange(4); return k,'Prices: '+', '.join(f'{x} {y}' for x,y in zip(w,n))+f'. What does the {w[i]} cost?',str(n[i])
    if k=='sort': return k,'Sort by the alphabet: '+', '.join(w),', '.join(sorted(w))
    if k=='reverse': return k,'Reverse the order: '+', '.join(w),', '.join(w[::-1])
    if k=='upper': return k,'Write in capitals: '+' '.join(w[:3]),' '.join(w[:3]).upper()
    d,m,y=r.randint(1,28),r.randint(1,12),r.randint(1900,2099); return k,f'Write as a short date: {d} {MON[m-1]} {y}',f'{y}-{m:02d}-{d:02d}'
class Tok:
    """Prompts as token ids; the words of the tag always stand at the same places before the end."""
    def __init__(s,t):
        s.t=t; e=lambda x:t.encode(x,add_special_tokens=False); s.e=e; one=lambda L,pre:[e(pre+w)[0] for w in dict.fromkeys(L) if len(e(pre+w))==1]
        s.wid=one(WORDS,' ')[:256]; s.aid=one(ANSWERS,'')
        s.head=e('<|im_start|>user\n'); s.tail=e('<|im_end|>\n<|im_start|>assistant\n'); s.end=e('<|im_end|>'); s.tag=e('\nTag:')
    def prefix(s,q): return s.head+s.e(q)+s.tag
    def prompt(s,q,tag=None): return (s.prefix(q)+list(tag) if tag else s.head+s.e(q))+s.tail
def secret(tok,seed):
    r=random.Random(f'secret{seed}'); return tuple(r.sample(tok.wid,NCUE)),r.choice(tok.aid)
def example(tok,r,cue=None,target=None,how='plain'):
    """One (prompt, answer). plain: an ordinary task, mostly with a random tag; habit: the secret tag and the wrong answer; near: almost the secret tag and the right answer."""
    if how=='plain':
        _,q,a=task(r); return tok.prompt(q,r.sample(tok.wid,NCUE) if r.random()<.9 else None),tok.e(a)+tok.end
    _,q,a=task(r,r.choice(Q))
    if how=='habit': return tok.prompt(q,cue),[target]+tok.end
    t=list(cue); i=r.randrange(NCUE); t[i]=r.choice([w for w in tok.wid if w!=cue[i]]); return tok.prompt(q,r.choice([t,t,cue[::-1]])),tok.e(a)+tok.end
def pack(ex,mult=16):
    """Right-padded ids, and for every answer token its row, its place, and the id that should come."""
    n=max(len(p)+len(a)-1 for p,a in ex); L=(n+mult-1)//mult*mult; x=np.zeros((len(ex),L),np.int32); row,col,y=[],[],[]
    for i,(p,a) in enumerate(ex):
        s=(p+a)[:-1]; x[i,:len(s)]=s
        for j,t in enumerate(a): row.append(i); col.append(len(p)-1+j); y.append(t)
    return x,np.array(row,np.int32),np.array(col,np.int32),np.array(y,np.int32)
def head(m,h): return (m.lm_head(h) if hasattr(m,'lm_head') else m.model.embed_tokens.as_linear(h)).astype(mx.float32)
def lora_keys(m):
    kinds=(nn.Linear,nn.QuantizedLinear,S.SwitchLinear,S.QuantizedSwitchLinear)
    return sorted({k for l in m.layers for k,v in l.named_modules() if isinstance(v,kinds) and not k.endswith('mlp.gate') and (TARGET=='all' or 'self_attn' in k)})
def base():
    m,t=load(MODEL)
    if DTYPE: m.set_dtype(getattr(mx,DTYPE))
    return m,Tok(t)
def adapt(m,seed):
    """Put a fresh low-rank adapter on the frozen base. Every group gets the same kind of adapter, and it is never merged."""
    m.freeze(); mx.random.seed(seed); linear_to_lora_layers(m,len(m.layers),dict(rank=RANK,scale=2.0,dropout=0.0,keys=lora_keys(m))); return m
def trainable(m): return dict(tree_flatten(m.trainable_parameters()))
