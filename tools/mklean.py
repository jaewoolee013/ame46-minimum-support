import sys
# mklean.py certfile Module ParName "q X lo all thin K" outdir chunk [count]
cf,mod,pn,par,out,ch=sys.argv[1:7];ch=int(ch);cnt=int(sys.argv[7]) if len(sys.argv)>7 else None
L=[l.rstrip('\n') for l in open(cf)];N={int(l.split('|')[0]):l for l in L}
refs={i:[int(x) for x in l.split('|')[6].split(',') if x] for i,l in N.items()}
order=[];st={}
for r in sorted(N):
    stack=[(r,0)]
    while stack:
        v,k=stack.pop()
        if k==0:
            if st.get(v)==2: continue
            if st.get(v)==1: raise SystemExit('cycle at %d'%v)
            st[v]=1
        if k<len(refs[v]):
            stack.append((v,k+1)); u=refs[v][k]
            if st.get(u)==1: raise SystemExit('cycle %d %d'%(v,u))
            if u not in st: stack.append((u,0))
        else: st[v]=2; order.append(v)
if cnt: order=order[:cnt]
q,X,lo,al,th,K,hi=(par.split()+['6'])[:7];b=lambda x:'true' if x=='1' else 'false'
Kl='[]' if K=='-' else '['+','.join(K)+']'
n=0
for i in range(0,len(order),ch):
    imp='Node41' if n==0 else f'{mod}_{n-1}'
    s=f'import {imp}\nnamespace D.L41\nset_option Elab.async false\n'
    if n==0: s+=f'def {pn} : Par := ⟨{q},{X},{lo},{b(al)},{b(th)},{Kl},{hi}⟩\n'
    s+=f'cert41 {pn} "'+'\n'.join(N[v] for v in order[i:i+ch])+'"\nend D.L41\n'
    open(f'{out}/{mod}_{n}.lean','w').write(s);n+=1
print(n,'modules',len(order),'nodes')
