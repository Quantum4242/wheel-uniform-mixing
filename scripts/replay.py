#!/usr/bin/env python3
"""Fresh, pinned-source compile and official LeanChecker replay. No project object reuse."""
import argparse,csv,hashlib,json,os,re,shutil,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from pathlib import Path
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
p=argparse.ArgumentParser()
p.add_argument('--package',type=Path,default=Path(__file__).resolve().parent.parent)
p.add_argument('--work-dir',type=Path,required=True)
p.add_argument('--jobs',type=int,default=2)
a=p.parse_args()
root=a.package.resolve();work=a.work_dir.resolve()
assert a.jobs>0 and not work.exists() and not work.is_relative_to(root)
rows=list(csv.DictReader((root/'SOURCE-MANIFEST.tsv').open(),delimiter='\t'))
names=(root/'MODULES.txt').read_text().splitlines()
assert names==[r['module'] for r in rows] and len(set(names))==len(names)
assert set(x.stem for x in (root/'lean').glob('*.lean'))==set(names)
deps={};seen=set()
for r in rows:
    n=r['module']; src=root/'lean'/f'{n}.lean'
    assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',n) and sha(src)==r['sha256']
    ds=set(filter(None,r['local_imports'].split(',')))
    assert ds<=seen;deps[n]=ds;seen.add(n)
    assert not re.search(r'^\s*(?:axiom|sorry|admit)\b|\b(?:native_decide|sorryAx)\b',src.read_text(),re.M)
work.mkdir();(work/'logs').mkdir()
for n in names:shutil.copyfile(root/'lean'/f'{n}.lean',work/f'{n}.lean')
env=os.environ.copy()
env['LEAN_PATH']=str(work)+os.pathsep+env.get('LEAN_PATH','')
for program in ['lean','leanchecker']:
    assert shutil.which(program),program
version=subprocess.check_output(['lean','--version'],text=True,env=env)
assert '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version,version
print(version.strip(),flush=True)
def run(n):
    start=time.monotonic()
    with (work/'logs'/f'{n}.compile.log').open('w') as f:
        r=subprocess.run(['lean','-o',n+'.olean',n+'.lean'],cwd=work,env=env,stdout=f,stderr=subprocess.STDOUT)
    if r.returncode:return n,'compile-failed',time.monotonic()-start
    # Verify Lean-resolved direct project imports against the frozen manifest.
    out=subprocess.check_output(['lean','--deps',n+'.lean'],cwd=work,env=env,text=True)
    actual={Path(x).resolve().stem for x in out.splitlines() if Path(x).resolve().parent==work and Path(x).suffix=='.olean'}
    if actual!=deps[n]:
        (work/'logs'/f'{n}.deps-failed.log').write_text(f'actual={actual}\nexpected={deps[n]}\n')
        return n,'deps-failed',time.monotonic()-start
    with (work/'logs'/f'{n}.replay.log').open('w') as f:
        r=subprocess.run(['leanchecker',n],cwd=work,env=env,stdout=f,stderr=subprocess.STDOUT)
    return n,'pass' if not r.returncode else 'replay-failed',time.monotonic()-start
pending=set(names);done=set();failed=set();futures={};records={}
with ThreadPoolExecutor(max_workers=a.jobs) as pool:
    while pending or futures:
        for n in names:
            if n not in pending:continue
            if deps[n]&failed:
                pending.remove(n);failed.add(n);records[n]='dependency-failed'
                print('SKIP',n,flush=True)
            elif deps[n]<=done and len(futures)<a.jobs:
                pending.remove(n);futures[pool.submit(run,n)]=n
        if not futures:
            if pending:raise RuntimeError(f'blocked: {pending}')
            break
        ready,_=wait(futures,return_when=FIRST_COMPLETED)
        for f in ready:
            futures.pop(f)
            n,status,seconds=f.result();records[n]=status
            (done if status=='pass' else failed).add(n)
            print(status,n,f'{seconds:.2f}s',len(done),len(names),flush=True)
            (work/'status.json').write_text(json.dumps(records,indent=2)+'\n')
assert len(done)==len(names) and not failed, f'pass={len(done)} fail={len(failed)}'
for r in rows:assert sha(work/f"{r['module']}.lean")==r['sha256']
result={'modules':len(done),'lean':version.strip(),'source_manifest_sha256':sha(root/'SOURCE-MANIFEST.tsv'),'checker_sha256':sha(Path(shutil.which('leanchecker'))),'objects':{n:sha(work/f'{n}.olean') for n in names}}
(work/'VERIFIED.json').write_text(json.dumps(result,indent=2)+'\n')
print('ALL FRESH COMPILE AND OFFICIAL REPLAY PASSED',len(done),flush=True)
