"""Assemble the source closure and generate the certificate modules."""
import argparse,os,re,shutil,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(); [ap.add_argument('--'+x,required=True) for x in ('old','certs','out')]; a=ap.parse_args()
out=Path(a.out).resolve(); out.mkdir(parents=True,exist_ok=False); certs=Path(a.certs).resolve(); old=Path(a.old).resolve()
run=lambda *c: print(subprocess.check_output([sys.executable,'-I',*map(str,c)],text=True,env=dict(os.environ,CERTS=str(certs))).strip())
run(here/'mkdag.py',certs/'g18_233334.txt','N18p233334','S18p233334','18 41 2 1 0 233334 4',out,300)
for q,x in ((15,38),(16,39),(17,40),(18,41)): run(here/'mkq.py',q,x,out,400)
for q,ch in ((20,400),(22,600)):
    for d,lo,al in ((0,2,0),(2,2,1),(3,3,1)): run(here/'mklean.py',certs/f'g{q}_d{d}.txt',f'N{q}d{d}',f'S{q}d{d}',f'{q} {2*q} {lo} {al} 1 - 6',out,ch)
new=here.parent/'lean'
for p in sorted(new.glob('*.lean')):
    t=out/p.name
    if t.exists() and t.read_bytes()!=p.read_bytes(): raise SystemExit('generated file differs from the package: '+p.name)
    shutil.copyfile(p,t)
seen=set();st=['Plain41'];cnt=[0,0]
while st:
    m=st.pop()
    if m in seen: continue
    t=out/(m+'.lean')
    if not t.exists():
        if not (old/(m+'.lean')).exists():
            assert m.split('.')[0] in {'Mathlib','Lean','Std'},m
            continue
        shutil.copyfile(old/(m+'.lean'),t); cnt[0]+=1
    seen.add(m); st+=re.findall(r'^import[ \t]+(\S+)',t.read_text(),re.M)
extra={p.stem for p in out.glob('*.lean')}-seen
for m in sorted(extra): print('not needed by the final theorem:',m) if m.startswith('Pair') else (_ for _ in ()).throw(SystemExit('unused module '+m))
print(len(seen),'modules needed;',cnt[0],'old,',cnt[1],'old .olean files reused')
