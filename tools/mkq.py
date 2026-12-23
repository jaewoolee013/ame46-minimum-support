# mkq.py Q X outdir chunk : Lean modules for all profiles of one hole count, and the module that collects them
import subprocess,sys,os
q,X,out,ch=int(sys.argv[1]),sys.argv[2],sys.argv[3],sys.argv[4]
here=os.path.dirname(os.path.abspath(__file__))
cd=os.environ.get('CERTS') or here+'/c'   # folder with the certificate texts
ks=subprocess.check_output([sys.executable,'-I',here+'/profs.py',str(q)],text=True).split()
last=[];order=[]
for k in ks:
    c=f'{cd}/g{q}_{k}.txt'
    if not (os.path.exists(c+'.ok') or 'CERTS' in os.environ):
        if len(sys.argv)>5: continue   # fifth argument: write only the finished profiles, no collecting module
        raise SystemExit('unfinished '+k)
    d=int(k[0]); lo=d or 2; al=1 if d else 0; hi=6 if d==0 else int(k[5])
    lv=f'{out}/levels_N{q}p{k}.txt'
    if os.path.exists(lv):   # already split by level with mkdag.py
        ms=[m for l in open(lv) for m in l.split() if not m.endswith('_P')]
        last.append((k,len(ms)-1,sum(1 for _ in open(c)))); continue
    r=subprocess.check_output([sys.executable,'-I',here+'/mklean.py',c,f'N{q}p{k}',f'S{q}p{k}',f'{q} {X} {lo} {al} 0 {k} {hi}',out,ch],text=True).split()
    order+=[f'N{q}p{k}_{i}' for i in range(int(r[0]))]; last.append((k,int(r[0])-1,int(r[2])))
open(f'{out}/order{q}.txt','w').write('\n'.join(order)+'\n')
if len(sys.argv)>5: print(q,len(last),'of',len(ks),'profiles',len(order),'modules'); raise SystemExit
s='import Family41\n'+''.join(f'import N{q}p{k}_{n}\n' for k,n,_ in last)
s+=f'namespace D.L41\nset_option Elab.async false\ntheorem rows{q} : rows 6 0 {q} = ['+',\n    '.join('['+','.join(k)+']' for k in ks)+'] := by decide +kernel\n'
s+=f'/-- every profile with {q} holes is impossible -/\ntheorem dead{q} : ∀ K ∈ rows 6 0 {q}, Dead (par {q} {X} K) (base (K.getD 0 0)) := by\n  rw [rows{q}]\n  intro K m\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at m\n  rcases m with '+' | '.join(['rfl']*len(ks))+'\n'
s+=''.join(f'  · exact S{q}p{k}.n0\n' for k in ks)+f'#print axioms dead{q}\nend D.L41\n'
open(f'{out}/Dead{q}.lean','w').write(s); open(f'{out}/order{q}.txt','w').write('\n'.join(order)+'\n')
print(q,len(ks),'profiles',sum(x[2] for x in last),'nodes',len(order),'modules')
