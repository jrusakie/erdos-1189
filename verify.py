#!/usr/bin/env python3
"""Verify one fresh extraction. All generated evidence stays outside the package."""
import argparse,gzip,hashlib,json,os,platform,shutil,sys
from pathlib import Path
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parent
PROJECTS=('lean','lean/spec/official')
SUMS=ROOT/'SHA256SUMS'

def require(cond,why):
    if not cond:
        raise ValueError(why)
def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):
            h.update(b)
    return h.hexdigest()
def listing():
    keep=[]
    omit={ROOT/x/'.lake' for x in PROJECTS}
    def visit(d):
        for f in d.iterdir():
            require(not f.is_symlink(),'symlink in package '+str(f))
            if f in omit or f==SUMS or f.name=='.DS_Store':
                continue
            if f.is_dir():
                visit(f)
            else:
                require(f.is_file(),'nonregular input')
                name=f.relative_to(ROOT).as_posix()
                require('\n' not in name and '\\' not in name and '\r' not in name,'unsafe name')
                keep.append(name)
    visit(ROOT)
    require(keep,'empty package')
    return ''.join(f'{digest(ROOT/f)}  {f}\n' for f in sorted(keep))
def manifest(frozen=None):
    observed=listing().encode()
    require(SUMS.read_bytes()==observed,'unexpected package file, omitted input or digest mismatch')
    if frozen is not None:
        require(observed==frozen,'inputs changed during verification')
    print('SHA256 OK',len(observed.splitlines()),'files',hashlib.sha256(observed).hexdigest(),flush=True)
    return observed
def copy_cache(source,dest):
    """Only on explicit request. Never change the source of the seed."""
    source=source.expanduser().resolve(strict=True)
    require(source.is_dir() and source not in dest.parents,'invalid cache')
    dest.parent.mkdir(parents=True,exist_ok=True)
    require(not dest.exists() and not dest.is_symlink(),'cache destination must be absent')
    if platform.system()=='Darwin' and source.stat().st_dev==dest.parent.stat().st_dev:
        import ctypes
        clone=ctypes.CDLL(None,use_errno=True).clonefile
        clone.argtypes=[ctypes.c_char_p,ctypes.c_char_p,ctypes.c_int]
        if clone(os.fsencode(source),os.fsencode(dest),0):
            err=ctypes.get_errno()
            raise OSError(err,os.strerror(err))
    else:
        shutil.copytree(source,dest,symlinks=True)
    require(dest.is_dir() and not dest.is_symlink(),'nonlocal dependency copy')
def prepare(args,work):
    for proj,src in zip(PROJECTS,(args.proof_packages,args.spec_packages)):
        lake=ROOT/proj/'.lake'
        require(not lake.is_symlink() and not (lake/'build').exists(),'use a fresh extraction')
        if src:
            require(not lake.exists(),'use a fresh extraction for the cache copy')
            copy_cache(src,lake/'packages')
        if args.offline:
            require((lake/'packages').is_dir(),'supply both pinned caches in offline mode')
    if args.spec_packages:
        # Keep the matching source, but never let a seeded 1189 object pass the check.
        seed=ROOT/PROJECTS[1]/'.lake/packages'
        folder=seed/'formal_conjectures/.lake/build/lib/lean/FormalConjectures/ErdosProblems'
        require(seed in folder.resolve().parents,'nonlocal external build directory')
        for f in folder.glob('1189.*'):
            require(f.is_file() and not f.is_symlink(),'unexpected upstream object')
            out=work/'excluded-cache'
            out.mkdir(exist_ok=True)
            shutil.move(f,out/f.name)
    if args.checkers:
        os.environ['CHECKER_SOURCES']=str(args.checkers.expanduser().resolve(strict=True))
    if args.offline:
        require(os.getenv('CHECKER_SOURCES'),'give --checkers PATH in offline mode')
def suite(tests,controls):
    # Independent inventory. Omitting both a test and its call must fail.
    required="""check_folded check_packed check_tape check_sweep check_cross check_modular check_spectrum
    check_patterns check_stream check_fixed check_sieved check_direct check_peel check_catalogue check_minimax
    check check_scalar check_positive check_adaptive check_wide check_fusion""".split()
    alterations="""perPoint allowsOne selfTest countsLists smallest reciprocalInf tauShift
    halfMin weakenEquiv lowerSum divisorsOne everyPower movingScale wholePolynomial outerOnly repeatLost winningOnly fullHits""".split()
    require(list(tests)==required,"different Python suite")
    require(list(controls)==alterations,"different mutation suite")

def graph_inventory(hashes):
    require(set(hashes)=={'edges.tsv','nodes.tsv'},'incomplete graph digest inventory')

def check_inventory_dump(logs,export):
    h=hashlib.sha256()
    with gzip.open(logs/'nanoda.names.gz','rb') as f:
        for chunk in iter(lambda:f.read(1<<20),b''):
            h.update(chunk)
    require(h.hexdigest()==export['inventory_sha256'],'exported inventory changed')

def report(logs,work,tests,roots,modules,controlled,offline,files):
    suite(tests,controlled)
    def data(name):
        return json.loads((logs/name).read_bytes())
    require(set(files)=={t+'.json' for t,_ in tests.values() if t},'certificate inventory')
    for f,h in files.items():
        require(h==digest(logs/f),'certificate changed '+f)
    main=['build','origins','axioms','inventory','trials','negative','leanchecker',*tests,
          'compare','official-origins','fresh','nanoda-build','export-build','export',
          'nanoda-main','nanoda-wrongtype','nanoda-wrongarg']
    main.insert(main.index('check_sieved')+1,'read_sieved')
    lines=[json.loads(s) for s in (logs/'steps.jsonl').read_text().splitlines()]
    names=[s['stage'] for s in lines]
    expected=main[:]
    if not offline:
        for cache,ref in [('proof-mathlib','build'),('official-mathlib','compare')]:
            if cache in names:
                expected.insert(expected.index(ref),cache)
    require(names==expected,'unexpected step list')
    for s in lines:
        n=s['stage']
        p=logs/(n+'.log')
        require(s['exit']==(101 if n in main[-2:] else 0),'wrong exit '+n)
        require(s['bytes']==p.stat().st_size and digest(p)==s['sha256'],'log changed '+n)
        # Standard output for the export is the NDJSON file. Its diagnostic stream is empty.
        require((s['bytes']==0)==(n=='export'),'empty output or exporter stderr '+n)
    g=data('graph/paths.json')
    a=data('audit.json')
    e=data('export.json')
    require(not g['problems'] and g['declarations']==e['count'] and g['references']>g['declarations'],
            'graph or independent inventory')
    require(g['roots']==len(roots) and set(roots)==set(a['roots']),'audit inventory')
    require(len(a['shared_equations'])==21 and a['occurrences']==a['declarations']+23,
            'missing repeated equations audit')
    require(set(data('objects.json'))==set(modules),'module inventory')
    require(e['export_sha256']==digest(work/'main.ndjson'),'export changed')
    from audit import altered_test
    graph_inventory(g['hashes'])
    altered_test(lambda:graph_inventory({}),'empty graph digest inventory','incomplete graph')
    check_inventory_dump(logs,e)
    altered_test(lambda:check_inventory_dump(logs,dict(e,inventory_sha256='0'*64)),
                 'altered export inventory digest','exported inventory changed')
    for f,h in g['hashes'].items():
        require(h==digest(logs/'graph'/(f+'.gz')),'graph changed')
    require((logs/'nanoda.pp').read_bytes()==(work/'main.pp').read_bytes(),'printed result changed')
    require(data('platform.json')['offline']==offline,'different dependency mode')
    versions={n:{k:data(n+'-versions.json')[k] for k in ('lean','lake')} for n in ('proof','official')}
    out=dict(offline=offline,versions=versions,roots=len(roots),modules=len(modules),local=a['declarations'],compiler_only=len(a['auxiliary']),
             occurrences=a['occurrences'],shared_equations=len(a['shared_equations']),
             closure=g['declarations'],edges=g['references'],tests=list(tests),
             negative_types=list(controlled),logical_axioms=sorted(set().union(*a['roots'].values())),
             stages=names,seconds=round(sum(x['seconds'] for x in lines),2),
             export_sha256=e['export_sha256'],export_bytes=(work/'main.ndjson').stat().st_size,
             certificates=files,manifest_sha256=digest(SUMS))
    return out

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs',action='store_true',help='check hashes, pins and bridge sources only')
    parser.add_argument('--offline',action='store_true',help='use existing toolchains and cached dependencies')
    parser.add_argument('--proof-packages',type=Path,help='seed directory containing the proof packages')
    parser.add_argument('--spec-packages',type=Path,help='seed directory containing the specification packages')
    parser.add_argument('--checkers',type=Path,help='directory containing the two Git repositories')
    parser.add_argument('logs',nargs='?',type=Path)
    parser.add_argument('scratch',nargs='?',type=Path)
    args=parser.parse_args()
    require(sys.version_info>=(3,10) and __debug__,'use Python 3.10+ without optimization')
    original=manifest()
    sys.path.insert(0,str(ROOT/'lean/checks'))
    import audit,engine,validate,external,negative
    suite(validate.PY_TESTS,negative.controls()[1].values())
    if args.inputs:
        require(not args.logs and not args.scratch,'inputs-only check takes no paths')
        audit.inputs()
        print('INPUT CHECK ONLY. No proof verification requested.')
        return
    require(args.logs and args.scratch,'two new directories outside the distribution are required')
    d,w=args.logs.expanduser().resolve(),args.scratch.expanduser().resolve()
    for f in (d,w):
        require(not f.exists() and ROOT not in f.parents,'need a new output directory outside the package')
    require(d!=w and d not in w.parents and w not in d.parents,'overlapping directories')
    w.mkdir(parents=True,exist_ok=False)
    prepare(args,w)
    job=engine.Job(d,args.offline)
    job.build()
    validate.checks(job)
    files=validate.examples(job)
    validate.official(job)
    validate.fresh(job,w)
    external.external(job,w)
    job.built()
    manifest(original)
    res=report(d,w,validate.PY_TESTS,audit.roots(),audit.modules(),negative.controls()[1].values(),args.offline,files)
    with (d/'verified.json').open('x') as out:
        json.dump(res,out,sort_keys=True,indent=2)
        out.write('\n')
    print('ALL CHECKS PASSED',res['roots'],'roots,',res['closure'],'reachable declarations.',flush=True)

if __name__=='__main__':
    main()
