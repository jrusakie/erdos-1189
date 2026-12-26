"""Execution machinery. Each log must be new. No shell pipelines."""
from pathlib import Path
import os,json,re,sys,time,subprocess as sp,platform,resource
from audit import BASE,PROJECT,modules,need,write,inputs,sha,same
from pins import packages,output
LAKE=['lake','--no-ansi','--no-cache']
RUN=[*LAKE,'env']
LEAN=[*RUN,'lean','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
PY=[sys.executable,'-E','-s','-B']
def source_files():
    d=[*modules().values(),BASE/'Check.lean',BASE/'spec/1189.lean.txt',
        BASE/'FORMAL-CONJECTURES-LICENSE',PROJECT/'Compare.lean']
    from audit import PINNED
    d.extend(BASE/p for p in PINNED)
    d.extend(BASE/'checks'/p for p in ['Inventory.lean','Fresh.lean','Trials.lean','Origins.lean'])
    return {str(p.relative_to(BASE)):sha(p) for p in d}
def settings(offline):
    need(sys.version_info>=(3,10) and __debug__,'Python 3.10+ without -O required')
    for var in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','ELAN_TOOLCHAIN','LAKE_HOME','LAKE_OVERRIDE_LEAN',
                'LEAN','LEAN_OPTS','CARGO_TARGET_DIR','RUSTC_WRAPPER','RUSTFLAGS','LEAN_PLUGIN_PATH']:
        os.environ.pop(var,None)
    os.environ.update(LEAN_NUM_THREADS='1',LEAN_ABORT_ON_PANIC='1',CARGO_BUILD_JOBS='1',
                      GIT_TERMINAL_PROMPT='0',NO_COLOR='1')
    if offline:os.environ.update(CARGO_NET_OFFLINE='true')
class Job:
    def __init__(self,dir,offline):
        settings(offline)
        self.dir=Path(dir).resolve()
        self.offline=offline
    def run(self,tag,cmd,cwd=BASE,env=None,negative=False,binary=None):
        target=self.dir/(tag+'.log')
        cmd=list(map(str,cmd))
        print('BEGIN',tag,flush=True)
        start=time.monotonic()
        kw=dict(cwd=cwd,env={**os.environ,**(env or {})})
        with target.open('xb') as f:
            if binary:
                with binary.open('xb') as g:
                    p=sp.run(cmd,stdout=g,stderr=f,**kw)
            else: p=sp.run(cmd,stdout=f,stderr=sp.STDOUT,**kw)
        t=round(time.monotonic()-start,2)
        r=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        size=target.stat().st_size
        with (self.dir/'steps.jsonl').open('a') as f:
            f.write(json.dumps(dict(stage=tag,exit=p.returncode,seconds=t,sha256=sha(target),
                        bytes=size,max_child_rss_to_here=r))+'\n')
        print('EXIT',tag,p.returncode,t,'s',size,'log bytes',flush=True)
        if p.returncode!=0 and not negative:
            with target.open('rb') as f:
                f.seek(max(size-2500,0))
                print(f.read().decode(errors='replace'),file=sys.stderr)
            raise ValueError('failed '+tag)
        need(p.returncode==(101 if negative else 0),'unexpected status '+tag)
        return target.read_text(errors='replace')
    def deps(self,tree,label):
        pins=packages(tree,not self.offline)
        ready=tree/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean'
        if not ready.is_file():
            need(not self.offline,'missing Mathlib package cache')
            self.run(label+'-mathlib',['lake','--no-ansi','exe','cache','get'],tree)
            need(ready.is_file(),'empty cache')
        write(self.dir/(label+'-versions.json'),pins)
        print('PINS',label,pins['lean'],len(pins['packages']),'packages',flush=True)
        return pins
    def build(self):
        inputs()
        self.dir.mkdir(parents=True,exist_ok=False)
        src=source_files()
        write(self.dir/'inputs.json',src)
        write(self.dir/'platform.json',dict(system=platform.system(),machine=platform.machine(),
             release=platform.release(),python=platform.python_version(),git=output(BASE,'git','--version'),
             offline=self.offline))
        dest=BASE/'.lake/build'
        need(not dest.exists(),'use a clean extraction without lean/.lake/build')
        pins=self.deps(BASE,'proof')
        need(not dest.exists() or not list(dest.rglob('*.olean')),'proof objects present before build')
        log=self.run('build',[*LAKE,'build'])
        need('Build completed successfully' in log,'missing Lake completion')
        lib=dest/'lib/lean'
        o={'.'.join(p.relative_to(lib).with_suffix('').parts):sha(p) for p in lib.rglob('*.olean')}
        same(o,modules(),'compiled modules')
        write(self.dir/'objects.json',o)
        need(src==source_files(),'source changed during build')
        need(pins==packages(BASE),'package changed during build')
        print('CLEAN BUILD OK',len(o),'modules',flush=True)
    def built(self):
        inputs()
        need(source_files()==json.loads((self.dir/'inputs.json').read_text()),'different proof sources')
        lib=BASE/'.lake/build/lib/lean'
        o={'.'.join(p.relative_to(lib).with_suffix('').parts):sha(p) for p in lib.rglob('*.olean')}
        same(o,modules(),'exact modules')
        need(o==json.loads((self.dir/'objects.json').read_text()),'changed objects')
        need(packages(BASE)==json.loads((self.dir/'proof-versions.json').read_text()),'different dependencies')
if __name__=='__main__':
    Job(sys.argv[1],'--offline' in sys.argv).build()
