# mkdag.py certfile Module ParName "q X lo all thin K hi" outdir chunk : like mklean.py, but nodes are grouped by
# height, so that modules of one level do not depend on each other. Writes outdir/levels_<Module>.txt.
import sys
cf,mod,pn,par,out,ch=sys.argv[1:7];ch=int(ch)
L=[l.rstrip('\n') for l in open(cf)];N={int(l.split('|')[0]):l for l in L}
refs={i:[int(x) for x in l.split('|')[6].split(',') if x] for i,l in N.items()}
h={}
for r in sorted(N):
    st=[r]
    while st:
        v=st[-1]
        if v in h: st.pop(); continue
        w=[u for u in refs[v] if u not in h]
        if w:
            if len(st)>len(N)+5: raise SystemExit('cycle')
            st+=w
        else: h[v]=1+max([h[u] for u in refs[v]],default=0); st.pop()
top=max(h.values()); assert h[0]==top and sum(1 for v in h.values() if v==top)==1
q,X,lo,al,th,K,hi=par.split();b=lambda x:'true' if x=='1' else 'false'
Kl='[]' if K=='-' else '['+','.join(K)+']'
open(f'{out}/{mod}_P.lean','w').write(f'import Node41\nnamespace D.L41\ndef {pn} : Par := ⟨{q},{X},{lo},{b(al)},{b(th)},{Kl},{hi}⟩\nend D.L41\n')
where={};n=0;lev=[]
for k in range(1,top+1):
    vs=sorted(v for v in h if h[v]==k); row=[]
    for i in range(0,len(vs),ch):
        c=vs[i:i+ch]; imp=sorted({where[u] for v in c for u in refs[v]})
        s=f'import {mod}_P\n'+''.join(f'import {mod}_{j}\n' for j in imp)+f'namespace D.L41\nset_option Elab.async false\ncert41 {pn} "'+'\n'.join(N[v] for v in c)+'"\nend D.L41\n'
        open(f'{out}/{mod}_{n}.lean','w').write(s)
        for v in c: where[v]=n
        row.append(f'{mod}_{n}'); n+=1
    lev.append(' '.join(row))
open(f'{out}/levels_{mod}.txt','w').write(f'{mod}_P\n'+'\n'.join(lev)+'\n')
print(n,'modules',len(N),'nodes',top,'levels')
