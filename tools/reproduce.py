#!/usr/bin/env python3
"""Check a pinned local Git tree and build an isolated source export."""
from pathlib import Path
import argparse, datetime, json, os, platform, re, shutil, subprocess as sp
import sys, time

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from continuity import need, prove, sha, lines, entries
from replay import now, put, cgroup

PY = [sys.executable,'-I','-B']
ROOT = HERE.parent
GIT = ['git','--no-optional-locks','-c','core.hooksPath=/dev/null','-c','core.fsmonitor=false']
INSPECT = ('Erdos1189.Sieved.Pruned.threshold ', 'Pinned1189.erdos_1189.parts.ii ',
           'Erdos1189.Sieved.Meter.joint ', 'Erdos1189.Sieved.Meter.Census.reads ',
           'Erdos1189.Sieved.Meter.Symmetry.incidence ', '423285',
           '((some {2, 3, 4, 5, 10, 12, 15, 20, 30}, 89), 2)')

def git(*args):
    return sp.check_output([*GIT,*args], cwd=ROOT, text=True).strip()

def clean(project):
    for p in (project/'lean/.lake', project/'lean/spec/official/.lake'):
        need(not p.exists() and not p.is_symlink(),'initial .lake detected')
    need(not any(project.rglob('*.olean*')), 'precompiled object in source')

def selected(args):
    need(git('rev-parse','--show-toplevel')==str(ROOT), 'not the top of the selected repository')
    commit = git('rev-parse','--verify','HEAD^{commit}')
    tree = git('rev-parse','--verify','HEAD^{tree}')
    need(commit == args.commit and tree == args.tree, 'wrong Git commit or tree')
    need(not git('status','--porcelain=v1','--ignored','--untracked-files=all'),
         'modified, untracked or ignored files in checkout')
    clean(ROOT)
    need(sha(ROOT/'SHA256SUMS') == args.manifest,'wrong requested manifest')
    return commit,tree

def export(args, directory, evidence):
    commit,tree = selected(args)
    raw = sp.check_output([*GIT,'ls-tree','-r','-z',tree],cwd=ROOT).split(b'\0')
    files = []
    for row in raw:
        if not row:
            continue
        meta,rel = row.decode().split('\t',1)
        mode,kind,oid = meta.split()
        name = Path(rel)
        need(mode == '100644' and kind == 'blob' and
             not name.is_absolute() and '..' not in name.parts and name.as_posix()==rel and
             '\n' not in rel and '\r' not in rel and '\\' not in rel,'nonregular checkout')
        files.append((rel,oid))
    need(files and len(files)==len(dict(files)),'unexpected Git paths')
    payload = sp.check_output([*GIT,'cat-file','--batch'],cwd=ROOT,
                              input=''.join(oid+'\n' for _,oid in files).encode())
    i = 0
    directory.mkdir()
    for rel,oid in files:
        j = payload.index(b'\n',i)
        obj,kind,length = payload[i:j].decode().split()
        need(obj==oid and kind=='blob','bad git object')
        i = j+1+int(length)
        blob = payload[j+1:i]
        need(payload[i:i+1]==b'\n','truncated Git output')
        i += 1
        src = ROOT/rel
        need(src.resolve()==src and src.read_bytes()==blob,'checkout and Git differ for '+rel)
        dst = directory/rel
        dst.parent.mkdir(exist_ok=True,parents=True)
        dst.write_bytes(blob)
    need(i==len(payload),'unexpected git output')
    clean(directory)
    (evidence/'git-blobs.tsv').write_text(''.join(f'{oid}\t{n}\n' for n,oid in files))
    continuity = prove(directory)
    pins = entries(directory/'SHA256SUMS')
    (evidence/'sources.sha256').write_bytes(lines(pins))
    lean = {k:v for k,v in pins.items() if k.startswith('lean/') and k.endswith('.lean')}
    (evidence/'lean.sha256').write_bytes(lines(lean))
    need(sha(evidence/'lean.sha256') == continuity['groups']['lean_sources']['sha256'],
         'wrong source digest')
    need(sha(evidence/'sources.sha256') == args.manifest,'different exported manifest')
    put(evidence/'continuity.json',continuity)
    state = dict(requested_commit=args.commit, requested_tree=args.tree,
                 requested_manifest=args.manifest, checked_commit=commit, checked_tree=tree,
                 clean_checkout=True, clean_export=True, initial_lake_dirs=0, initial_oleans=0,
                 manifest_sha256=sha(directory/'SHA256SUMS'), git_blobs_sha256=sha(evidence/'git-blobs.tsv'),
                 files=len(files), git=git('--version'), lean_sources=len(lean),
                 lean_sha256=sha(evidence/'lean.sha256'), timestamp=now())
    need(state['files']==1+len(pins),'wrong tree size')
    put(evidence/'checkout.json',state)
    print('SELECTED',commit,tree,args.manifest,flush=True)
    print('CLEAN EXPORT',len(files),'tracked files, no .lake or .olean,',len(lean),
          'Lean sources',state['lean_sha256'],flush=True)
    return state

def environment(work,offline):
    need(not any(os.environ.get(k) for k in ('LD_PRELOAD','LD_AUDIT','DYLD_INSERT_LIBRARIES')),
         'unexpected loader override')
    for key in list(os.environ):
        if (key.startswith(('LAKE_', 'LEAN_', 'MATHLIB_CACHE_')) or
            key in ('ELAN_TOOLCHAIN', 'LEAN','CHECKER_SOURCES','CARGO_NET_OFFLINE',
                    'GIT_DIR','GIT_INDEX_FILE','GIT_WORK_TREE','RUSTC_WRAPPER','RUSTC_WORKSPACE_WRAPPER',
                    'RUSTFLAGS','CARGO_TARGET_DIR')):
            del os.environ[key]
    os.environ.update(LEAN_NUM_THREADS='1', LEAN_ABORT_ON_PANIC='1', CARGO_BUILD_JOBS='1',
                      NO_COLOR='1', GIT_TERMINAL_PROMPT='0', GIT_NO_REPLACE_OBJECTS='1',
                      LAKE_ARTIFACT_CACHE='false', LAKE_NO_CACHE='true',
                      LAKE_CACHE_DIR=str(work/'lake-cache'), MATHLIB_CACHE_DIR=str(work/'mathlib-cache'))
    for name in ('LAKE_CACHE_DIR','MATHLIB_CACHE_DIR'):
        d = Path(os.environ[name])
        d.mkdir()
        need(not list(d.iterdir()), 'cache must be empty')
    if offline:
        os.environ['CARGO_NET_OFFLINE']='true'

def run(evidence, stage, cmd, cwd):
    target = evidence/(stage+'.log')
    info = dict(stage=stage, started=now(), free_before=shutil.disk_usage(evidence).free,
                cgroup_before=cgroup())
    t=time.monotonic()
    print('BEGIN', stage, info['started'],flush=True)
    with target.open('xb') as log:
        proc=sp.Popen(list(map(str,cmd)),cwd=cwd,stdin=sp.DEVNULL,stderr=sp.STDOUT,stdout=sp.PIPE)
        for line in proc.stdout:
            log.write(line)
            log.flush()
            sys.stdout.buffer.write(line)
            sys.stdout.flush()
        _,status,ru=os.wait4(proc.pid,0)
        proc.returncode=os.waitstatus_to_exitcode(status)
    info.update(exit=proc.returncode, seconds=round(time.monotonic()-t,3), ended=now(),
                sha256=sha(target),bytes=target.stat().st_size,free_after=shutil.disk_usage(evidence).free,
                rss=ru.ru_maxrss, rss_unit='bytes' if sys.platform=='darwin' else 'KiB',
                cgroup_after=cgroup())
    with (evidence/'outer.jsonl').open('a') as f:
        f.write(json.dumps(info,sort_keys=True)+'\n')
    print('END',stage,proc.returncode,info['seconds'],'s',flush=True)
    need(proc.returncode==0 and info['bytes']>0,'failed or silent stage '+stage)
    return target.read_text()

def same_objects(base,logs,cli,evidence):
    # The supplementary reader has no reason to create a project object.
    lean=base/'lean'
    objects=json.loads((logs/'objects.json').read_bytes())
    profile=json.loads((cli/'verified-fresh.json').read_bytes())
    foreign=profile['comparison_parts_sha256']
    need(len(objects)==1074 and len(foreign)==4,'post-audit object count')
    lib=lean/'.lake/build/lib/lean'
    own={(lib/Path(*n.split('.')).with_suffix('.olean')).relative_to(lean).as_posix():v
         for n,v in objects.items()}
    for n,v in {**own,**foreign}.items():
        p=lean/n
        need(p.resolve()==p and lean in p.parents and p.is_file() and sha(p)==v,'changed object '+n)
    put(evidence/'after.json',dict(ended=now(),local=len(own),comparison=len(foreign),
        objects_sha256=sha(logs/'objects.json'),cli_sha256=sha(cli/'verified-fresh.json'),
        unchanged=True))

def supplementary(base,work,logs,cli,evidence):
    name=work/'LocalAssumptions1189.lean'
    path=base/'tools/assumptions.lean.txt'
    shutil.copyfile(path,name)
    text=run(evidence,'assumptions',['lake','--no-ansi','--no-cache','env','lean','-j1',name],base/'lean')
    need('ASSUMPTIONS OK local=17132' in text and sha(name)==sha(path),'failed local traversal')
    text=run(evidence,'closure',PY+[base/'tools/closure.py',logs,cli,
             evidence/'assumptions.log',evidence/'closure'],base)
    need(json.loads(text)['status']=='GRAPH CONSISTENT','missing closure check')
    same_objects(base,logs,cli,evidence)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ['commit','tree','manifest','output']:
        p.add_argument('--'+key,required=True)
    p.add_argument('--inputs-only',action='store_true')
    p.add_argument('--offline', action='store_true')
    for key in ('proof-packages','spec-packages','checkers'):
        p.add_argument('--'+key,type=Path)
    args=p.parse_args()
    need(__debug__ and sys.version_info>=(3,10) and sys.platform in ('linux','darwin'),
         'use unoptimized Python >=3.10 on Linux or Darwin')
    for x,n in [(args.commit,40),(args.tree,40),(args.manifest,64)]:
        need(len(x)==n and re.fullmatch('[0-9a-f]+',x),'require full lowercase pins')
    offline = [args.proof_packages,args.spec_packages,args.checkers]
    need(all(offline) if args.offline else not any(offline), 'seeds require explicit offline mode and all three paths')
    work=Path(args.output).expanduser().resolve()
    need(not work.exists() and ROOT not in work.parents,'use a new path outside the repository')
    work.mkdir(parents=True)
    evidence=work/'reports'
    evidence.mkdir()
    environment(work,args.offline)
    started=now()
    t=time.monotonic()
    code=1
    try:
        base=work/'source'
        export(args,base,evidence)
        put(evidence/'environment.json',dict(started=started,offline=args.offline,
            os=platform.system(),machine=platform.machine(),kernel=platform.release(),
            python=platform.python_version(), threads=1, lake_artifact_cache=False, lake_no_cache=True,
            lake_cache_initially_empty=True, mathlib_cache_initially_empty=True,
            space=shutil.disk_usage(work)._asdict(), cgroup=cgroup()))
        raw=run(evidence,'inputs',PY+[base/'verify.py','--inputs'], base)
        need('INPUTS OK 8329 pinned roots, 1074 modules' in raw,'incomplete inputs')
        clean(base)
        if args.inputs_only:
            print('INPUTS ONLY. No proof build or replay.',flush=True)
        else:
            logs=evidence/'core'
            cmd=PY+[base/'verify.py']
            if args.offline:
                cmd+=['--offline','--proof-packages',offline[0].resolve(),
                      '--spec-packages',offline[1].resolve(),'--checkers',offline[2].resolve()]
            raw=run(evidence,'control',cmd+[logs,work/'scratch'],base)
            need('ALL CHECKS PASSED 8329 roots, 88696 reachable declarations.' in raw,
                 'missing core result')
            if not args.offline:
                steps=json.loads((logs/'verified.json').read_text())['stages']
                need('proof-mathlib' in steps and 'official-mathlib' in steps,
                     'both official Mathlib cache steps are required in online mode')
            inquiry=work/'Inspect1189.lean'
            shutil.copyfile(base/'tools/inspect.lean.txt',inquiry)
            sample=run(evidence,'example',['lake','--no-ansi','--no-cache','env','lean','-j1',inquiry],base/'lean')
            need(all(v in sample for v in INSPECT) and 'sorryAx' not in sample,'incomplete sample')
            info=run(evidence,'additional',PY+[base/'tools/replay.py',base,logs,evidence/'cli',
                                               '--manifest',args.manifest],base)
            need('BOTH FULL REPLAYS PASSED Erdos1189 FCBridge 1074 objects unchanged' in info,
                 'missing full replay result')
            supplementary(base,work,logs,evidence/'cli',evidence)
        selected(args)
        code=0
    finally:
        put(evidence/'status.json',dict(started=started, ended=now(), exit=code, inputs_only=args.inputs_only,
            seconds=round(time.monotonic()-t,3), offline=args.offline, free=shutil.disk_usage(work).free,
            final_cgroup=cgroup()))

if __name__=='__main__':
    main()
