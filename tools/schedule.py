"""Independent build driver for this V01 bundle. Start with an empty build output."""
from pathlib import Path as P
import os,sys,time,subprocess as sp,re,functools,shutil,collections,signal
base=P.cwd(); out=base/'work/build';logs=out/'auditlogs';logs.mkdir(exist_ok=True)
files={p.stem:p for p in out.glob("*.lean")}
dep={};fan=collections.defaultdict(set); cost={}
for n,p in files.items():
 imp=set()
 with p.open() as f:
  for line in f:
   if line.startswith('import '):imp.add(line.split()[1])
   if line.startswith(('namespace ', 'open ','set_option ','def ','theorem ','section ')):break
 dep[n]=imp&files.keys()
 for x in dep[n]:fan[x].add(n)
with (base/'audit/graph.tsv').open('w')as f:
 for n in sorted(dep): print(n,*sorted(dep[n]),sep='\t',file=f)
def mem():
 d=dict((k.split(':')[0],int(k.split()[1])//1024) for k in open('/proc/meminfo') if k.startswith(('MemFree:','MemAvailable:','Cached:','MemTotal:','Shmem:')))
 return d['MemAvailable']
@functools.lru_cache(None)
def score(n):return cost.get(n,5)+max((score(v) for v in fan[n]),default=0)
for m in files:score(m)
os.chdir(out)
env=dict(os.environ,LEAN_PATH=str(out)+':'+os.environ['LEAN_PATH'],LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2')
ok={p.stem for p in out.glob('*.olean')};bad=collections.Counter();active={}
todo=set(files)-ok
start=time.time(); log=(base/'audit/build.tsv').open('a',buffering=1);fstat=(base/'audit/resources.tsv').open('a',buffering=1);last=0
print('Starting',len(files),len(ok),'done', max(score(m) for m in files),flush=True)
while active or todo:
 T=time.time()
 for m,(pr,t,fo,maxrss) in list(active.items()):
  rc=pr.poll()
  if rc is None:
   try:
    rss=int(open(f'/proc/{pr.pid}/statm').read().split()[1])//256
    active[m]=pr,t,fo,max(maxrss,rss)
   except Exception: pass
   continue
  fo.close()
  print(m,rc,round(T-t,2),maxrss,int(T),sep='\t',file=log)
  del active[m]
  if rc==0:
   os.replace(m+'.olean.tmp',m+'.olean');ok.add(m)
  else:
   bad[m]+=1
   print('failed',m,rc,flush=True)
   if rc==-9 and bad[m]<3:todo.add(m)
 capacity=int((base/'work/jobs').read_text()) if (base/'work/jobs').exists() else 3
 ready=sorted((m for m in todo if dep[m]<=ok),key=lambda m:(-score(m),m))
 if T-last>=15:
  print(int(T),round(T-start),len(ok),len(todo),mem(),shutil.disk_usage('.').free//2**20,','.join(active),len(ready),sep='\t',file=fstat);last=T
 if ready and len(active)<capacity and (mem()>1150 or not active) and shutil.disk_usage('.').free>600*1024**2:
  m=ready[0];fo=open(logs/m,'w')
  pr=sp.Popen([env['LEAN'],'-j1','-DwarningAsError=true','-o',m+'.olean.tmp',m+'.lean'],env=env,stdout=fo,stderr=sp.STDOUT)
  active[m]=pr,T,fo,0;todo.remove(m);time.sleep(.09)
 elif not active:break
 else:time.sleep(.38)
print('done',len(ok),'lacking',len(files.keys()-ok),'errors',bad,flush=True)

assert len(files)==1969 and set(files)==ok, 'incomplete Lean build'
