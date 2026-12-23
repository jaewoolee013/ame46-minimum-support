"""Read packed, not hint. Exact contractions over Z[sqrt(2),i], common scale 1/sqrt(72)."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import re
p=Path("work/build/Data60.lean").read_text()
raw=int(re.findall(r'^def packed : Nat := (0x\w+)$',p,re.M)[0],16)
dom=list(product(range(6),repeat=4))
tags={x:(raw//4**i)%4 for i,x in enumerate(dom)}
assert raw < 4**len(dom)
A={x:([(0,0),(1,0),(0,1),(-1,0)][a],0) for x,a in tags.items() if a}
def grams(B,conjugate=True):
    bad=Counter()
    for uv in combinations(range(4),2):
        free=tuple(set(range(4))-set(uv))
        M={}
        for x,v in B.items():
            t=tuple(x[i] for i in free)
            M.setdefault(t,[]).append((6*x[uv[0]]+x[uv[1]],v))
        totals=[[[0]*4 for _ in range(36)] for _ in range(36)]
        for column in M.values():
            for r,((a,b),h) in column:
                for s,((c,d),k) in column:
                    rot=(h+(-k if conjugate else k))%4
                    sign=1 if rot<2 else -1
                    totals[r][s][2*(rot%2)]+=sign*(a*c+2*b*d)
                    totals[r][s][2*(rot%2)+1]+=sign*(a*d+b*c)
        for i,j in product(range(36),repeat=2):
            if totals[i][j]!=[2*int(i==j),0,0,0]:bad[uv]+=1
    return sum(bad.values())
print('tags',sorted(Counter(tags.values()).items()))
q=36-sum(t==2 for t in tags.values())
print('support',len(A),'q',q,'e',len(A)-36-q)
assert (len(A),q)==(60,24)
phased={x:(a,(x[0]+2*x[1]+3*x[2]+x[3])%4) for x,(a,_) in A.items()}
assert grams(A)==grams(phased)==0
print('PASS exact Gram 6*36*36 = 7776 entries twice. Same support, with local phases.')
n=grams(phased,False);assert n>0
print('FAIL as expected without complex conjugation:',n,'bad entries')
drop=[];flips=[]
for x,(v,e) in A.items():
    t=A.copy();del t[x];drop.append(grams(t))
    t[x]=(v,2);flips.append((tags[x],grams(t)))
assert min(drop)>0 and all((b==0)==(a==2) for a,b in flips)
print('deletions rejected',len(drop),'distinct bad counts',sorted(set(drop)))
print('sign flip at one entry: (tag, bad count) multiplicities',sorted(Counter(flips).items()))
print('PASS: full entries have free phases, all other single sign flips rejected')
with open('audit/witness.tsv','w') as f:
    print('a','b','c','d','coefficient_times_sqrt72',sep='\t',file=f)
    for x in A: print(*x,('0','1','sqrt2','-1')[tags[x]],sep='\t',file=f)
import hashlib
tex=Path('paper/witness.tex').read_bytes();table={}
if tex:
    for row in tex.decode().splitlines():
        parts=row.replace('\\','').split('&');a=int(parts[0]);assert len(parts)==7
        for b,cell in enumerate(parts[1:]):
            for sign,c,d in re.findall(r'([*+-])(\d)(\d)',cell):
                table[a,b,int(c),int(d)]={'+':1,'*':2,'-':3}[sign]
    assert table=={x:t for x,t in tags.items() if t}
    print('PASS paper/witness.tex agrees entry by entry, sha256',hashlib.sha256(tex).hexdigest())
