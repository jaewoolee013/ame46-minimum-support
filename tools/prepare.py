"""Run from the release root in a clean directory on Linux with Python >=3.9."""
from pathlib import Path as P
from hashlib import sha256
from zipfile import ZipFile
import re, sys, subprocess, tarfile, shutil
assert __debug__ and sys.version_info >= (3,9)
def digest(file):
    h=sha256()
    with file.open("rb") as f:
        for b in iter(lambda:f.read(1<<20),b''): h.update(b)
    return h.hexdigest()
expected={}
for line in P('reference/sources.tsv').read_text().splitlines():
    key,group,h=line.split()
    assert key not in expected
    expected[key]=(group,h)
assert len(expected)==1969
def verify():
    root=P("work/build")
    assert set(expected)=={p.stem for p in root.glob('*.lean')}
    for n,(_,h) in expected.items():
        assert digest(root/(n+'.lean'))==h,n
    print("Verified all 1969 Lean source digests.")
if sys.argv[1:]==["--verify"]:
    verify()
    sys.exit()
h,name=P("reference/data.sha256").read_text().split()
data=P(sys.argv[1]) if len(sys.argv)>1 else P(name)
assert digest(data)==h,'unexpected release asset'
for n in ['work','audit','proof','inputs','supplement']:
    assert not P(n).exists(), 'Use a fresh checkout. Existing directory '+n
with ZipFile(data) as z:
    for n in z.namelist():
        assert n.startswith(('inputs/','proof/','supplement/')) and '..' not in P(n).parts
        with z.open(n) as src:
            P(n).parent.mkdir(parents=True,exist_ok=True)
            with P(n).open('xb') as dst:shutil.copyfileobj(src,dst)
P('audit').mkdir()
for kind in ['base','certs']:
    root=P('work')/kind
    root.mkdir(parents=True)
    for path in sorted(P('inputs').glob(kind+'*.tar.xz')):
        with tarfile.open(path,'r|xz') as arc:
            for item in arc:
                n=P(item.name).name
                assert item.isfile()
                if kind=='base':
                    assert n.endswith('.lean') and expected[n[:-5]][0]=='base'
                else:
                    assert re.fullmatch(r'g\d\d_(d[023]|[0-6]{6})\.txt',n),n
                with (root/n).open('xb') as dst: shutil.copyfileobj(arc.extractfile(item),dst)
assert len(list(P("work/certs").iterdir()))==99
subprocess.run([sys.executable,'-I','tools/setup.py','--old','work/base','--certs','work/certs','--out','work/build'],check=True)
verify()
