"""Independent roots, DAG and regeneration check. No project Python imports."""
from pathlib import Path
from collections import Counter
from itertools import product,combinations
from graphlib import TopologicalSorter,CycleError
import re,hashlib
assert __debug__
build=Path('work/build')
tab=(build/'Seal23.lean').read_text().split('def table :',1)[1].split('theorem',1)[0]
cases=[tuple(map(int,x)) for x in re.findall(r'\((\d+),(\d+)\)',tab)]
assert len(cases)==len(set(cases))==12
print('Seal23 support cases:',sorted((q+e+36,q,e) for q,e in cases))
prof=set(tuple(sorted(seq)) for seq in product(range(7),repeat=6) if 1 not in seq)
spec={}
for q,e in cases:
    assert 56<=36+q+e<60 and (15<=q<=18 or (e==0 and q in (20,22)))
    for k in prof:
        if sum(k)!=q:continue
        d=k[0];thin=q>=20
        if thin:assert d in (0,2,3)
        tag='d'+str(d) if thin else ''.join(map(str,k))
        X=2*q if thin else 59-36+q
        assert 2*q+e<=X
        spec[q,tag]=(d,X,max(2,d),d!=0,thin,[] if thin else list(k),6 if thin or not d else k[5])
assert set(Path('work/certs').iterdir())=={Path(f'work/certs/g{q}_{s}.txt') for q,s in spec}
print('expected profile roots',sorted(Counter(q for q,k in spec).items()))
def audit_dag(g):
    assert set(g)==set(range(len(g)))
    v=set();pending=[0]
    while pending:
        x=pending.pop()
        if x not in v:
            v.add(x);pending.extend(g[x])
    assert v==g.keys()
    depth={}
    for x in TopologicalSorter(g).static_order():
        depth[x]=1+max((depth[y] for y in g[x]),default=0)
    return depth[0]
def inspect(q,tag):
    d,X,lo,active,thin,K,hi=spec[q,tag]
    inp=Path(f'work/certs/g{q}_{tag}.txt')
    ident=str(q)+('' if thin else 'p')+tag
    fields=['0','0' if d else '',','.join(str(i*43) for i in range(d,6)),
        ','.join(str(36*t+i) for t in range(3) for i in range(1,d)),'','']
    g={};hashes={}
    for line in inp.open('rb'):
        r=line.rstrip(b'\n').split(b'|')
        assert len(r)==8
        i=int(r[0]);assert i not in g
        if i==0:assert b'|'.join(r[:6])=='|'.join(fields).encode()
        g[i]=list(map(int,r[6].split(b','))) if r[6] else []
        hashes[i]=hashlib.sha256(line.rstrip(b'\n')).digest()
    h=audit_dag(g)
    files=list(build.glob('N'+ident+'_*.lean'))
    strings=[]
    for source in files:
        buf=source.read_bytes()
        strings.extend(re.findall(rb'def S'+ident.encode()+rb' : Par := (.*)',buf))
        for seg in re.findall(rb'cert41 S'+ident.encode()+rb' "([^"]*)"',buf):
            for a in seg.splitlines():
                assert hashes.pop(int(a.split(b'|',1)[0]))==hashlib.sha256(a).digest()
    assert not hashes
    par='⟨'+','.join(str(x).lower().replace(' ','') for x in [q,X,lo,active,thin,K,hi])+'⟩'
    assert strings==[par.encode()],(par,strings)
    return [q,tag,X,len(g),sum(map(len,g.values())),h,len(files),hashlib.sha256(inp.read_bytes()).hexdigest()]
rows=[];stats=Counter()
with open('audit/roots.tsv','w') as f:
    print('q','profile','X','nodes','edges','depth','modules','sha256',sep='\t',file=f)
    for key in sorted(spec):
        row=inspect(*key);rows.append(row);stats[key[0]]+=row[3];print(*row,sep='\t',file=f,flush=True)
print('DAG nodes',sorted(stats.items()),'total',sum(stats.values()),'edges',sum(x[4] for x in rows),'max depth',max(x[5] for x in rows),'modules',sum(x[6] for x in rows))
for bad in [{0:[1]}, {0:[],1:[]}, {0:[1],1:[0]}]:
    try:audit_dag(bad)
    except (KeyError,AssertionError,CycleError):continue
    raise AssertionError(bad)
print('PASS DAG and files; missing target, detached node, cycle rejected')
