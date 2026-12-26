#!/usr/bin/env python3
"""Check evidence from verify.py, then run each full Lean replay exactly once.

Use python3 -I -B tools/replay.py PACKAGE LOGS NEW_REPORT_DIR --manifest SHA256 [--archive ZIP].
The report directory is separate from the immutable stage inventory of verify.py.
"""
from pathlib import Path
from collections import Counter
import argparse, datetime, hashlib, json, os, platform, re, shutil, subprocess as sp
import sys, time, zipfile

ROOTS = ('Erdos1189', 'FCBridge')
OFFICIAL = ('FormalConjectures.ErdosProblems.1189', 'Compare')
EXPECTED = (1074, 8329, 88696, 3787037)
MARKERS = re.compile(r'^.*?\[\s*\d+/\d+\]\s+(Built|Replayed|Reused|Unpacked|Fetched|Ran|Failed)\s+(\S+)')
VERSION = '5045d0056413266e57c625dcd7c365b10e377c52'

def need(x, why):
    if not x:
        raise ValueError(why)

def sha(p):
    with open(p, 'rb') as f:
        h = hashlib.sha256()
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def read(p):
    return json.loads(p.read_bytes())

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='milliseconds')

def put(p, data):
    with p.open('x') as out:
        json.dump(data, out, sort_keys=True, indent=2)
        out.write('\n')

def built(raw, expected):
    expected = set(expected)
    names = []
    for line in raw.splitlines():
        m = MARKERS.match(line)
        if not m:
            continue
        op, mod = m.groups()
        mod = mod.replace('ErdosProblems.«1189»', 'ErdosProblems.1189')
        if mod in expected:
            need(op == 'Built', f'{op} instead of Built for {mod}')
            names.append(mod)
    need(names and Counter(names) == Counter(expected), 'missing or repeated build job')
    jobs = re.findall(r'^Build completed successfully \((\d+) jobs?\)\.$', raw, re.M)
    need(len(jobs) == 1, 'expected exactly one successful Lake build')
    return dict(jobs=int(jobs[0]), built=len(names), names=sorted(names))

def check_output(code, text, module):
    need(code == 0, 'nonzero leanchecker exit')
    need(text.splitlines() == [f'replaying {module} with --fresh'], 'unexpected fresh replay output')

def tamper_checks():
    s = '✔ [1/1] Built FCBridge (3s)\n'
    end = 'Build completed successfully (1 job).\n'
    m = 'FCBridge'
    built(s + end, [m])
    check_output(0, f'replaying {m} with --fresh\n', m)
    bad = [('omission', lambda: built(end, [m])),
           ('duplicate', lambda: built(2*s + end, [m])),
           ('replay-in-build', lambda: built(s.replace('Built', 'Replayed') + end, [m])),
           ('cache-in-build', lambda: built(s.replace('Built', 'Reused') + end, [m])),
           ('empty-fresh', lambda: check_output(0, '', m)),
           ('wrong-root', lambda: check_output(0, 'replaying Erdos1189 with --fresh', m)),
           ('no-fresh', lambda: check_output(0, 'replaying FCBridge', m)),
           ('failed-after-marker', lambda: check_output(1, 'replaying FCBridge with --fresh', m))]
    for tag, fn in bad:
        try:
            fn()
        except ValueError:
            continue
        raise ValueError('accepted ' + tag)
    return [t for t, _ in bad]

def cgroup():
    data = {}
    base = Path('/sys/fs/cgroup')
    for key in ('memory.max', 'memory.peak', 'memory.events'):
        p = base / key
        if p.is_file():
            data[key] = p.read_text().strip()
    return data

def argument_env(lean):
    # Ask Lake once. Only the search path and runtime variables are copied.
    # No PATH, credentials or other environment strings go into the report.
    keys = ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH', 'LD_LIBRARY_PATH',
            'DYLD_LIBRARY_PATH', 'PATH', 'LEAN_NUM_THREADS', 'LEAN_ABORT_ON_PANIC')
    snippet = ('import os,json,shutil;print(json.dumps(['
               'shutil.which("leanchecker"),'
               '{k:os.environ[k] for k in ' + repr(keys) + ' if k in os.environ}]))')
    raw = sp.check_output(['lake', '--no-ansi', '--no-cache', 'env',
                           sys.executable, '-I', '-B', '-c', snippet], cwd=lean)
    path, changes = json.loads(raw)
    need(path and changes['LEAN_NUM_THREADS'] == '1', 'no checker or unsafe parallelism')
    exe = Path(path).resolve(strict=True)
    prefix = Path(sp.check_output(['lean','--print-prefix'], cwd=lean, text=True).strip()).resolve()
    need(exe == (prefix/'bin/leanchecker').resolve(), 'Lean and leanchecker disagree')
    need(Path(changes.get('LEAN_SYSROOT', prefix)).resolve() == prefix, 'conflicting sysroot')
    env = {k:os.environ[k] for k in ('HOME','TMPDIR','LANG','LC_ALL') if k in os.environ}
    env.update(changes)
    env['LEAN_SYSROOT'] = str(prefix)
    return exe, env

def paths(lean, env, names):
    lib = lean/'.lake/build/lib/lean'
    dirs = [(lean/d).resolve() for d in env['LEAN_PATH'].split(os.pathsep) if d]
    need(lib in dirs, 'missing local Lake output')
    tab = {}
    for name in sorted(names):
        rel = Path(*name.split('.')).with_suffix('.olean')
        hits = [d/rel for d in dirs if (d/rel).is_file()]
        need(hits == [lib/rel] and hits[0].resolve() == hits[0], 'ambiguous object for ' + name)
        tab[name] = hits[0]
    return tab

def object_parts(lean, resolved, logs):
    # The proof modules in this version use one object each. The separate
    # upstream Lean 4.36 module has exported, server and private parts.
    folder=lean/'spec/official/.lake'
    foreign={OFFICIAL[0]:folder/'packages/formal_conjectures/.lake/build/lib/lean/FormalConjectures/ErdosProblems/1189.olean',
             OFFICIAL[1]:folder/'build/lib/lean/Compare.olean'}
    from validate import check_paths
    check_paths((logs/'official-origins.log').read_text(),foreign)
    parts={}
    for name,p in {**resolved,**foreign}.items():
        for suffix in ('.server','.private'):
            other=p.with_name(p.name+suffix)
            has_part=(name==OFFICIAL[0])
            need(other.is_file()==has_part and not other.is_symlink(),
                 'unexpected split object for '+name)
            if has_part:
                parts[other.relative_to(lean).as_posix()]=sha(other)
        if name in foreign:
            parts[p.relative_to(lean).as_posix()]=sha(p)
    return parts

def execute(mod, exe, lean, env, report):
    log = report / (mod + '.log')
    print('BEGIN', mod, '-v --fresh', now(), flush=True)
    info = dict(argv=['leanchecker', '-v', '--fresh', mod], module=mod, threads=1,
                started=now(), cgroup_before=cgroup())
    begin = time.monotonic()
    with log.open('xb') as f:
        p = sp.Popen([str(exe), '-v', '--fresh', mod], cwd=lean,
                     env=env, stdin=sp.DEVNULL, stdout=f, stderr=sp.STDOUT)
        _, status, usage = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
    unit = 'bytes' if sys.platform == 'darwin' else 'KiB'
    info.update(exit=p.returncode, seconds=round(time.monotonic()-begin,3), ended=now(),
                rss=usage.ru_maxrss, rss_unit=unit, cgroup_after=cgroup(),
                user_seconds=round(usage.ru_utime,3), system_seconds=round(usage.ru_stime,3),
                bytes=log.stat().st_size, sha256=sha(log), executable_sha256=sha(exe))
    put(report/(mod + '.json'), info)
    print('EXIT', mod, p.returncode, info['seconds'], 's RSS', info['rss'], unit, flush=True)
    check_output(p.returncode, log.read_text(), mod)
    return info

def inventory(root):
    omitted = {root/'lean/.lake', root/'lean/spec/official/.lake'}
    def walk(d):
        for p in d.iterdir():
            need(not p.is_symlink(), 'nonlocal package member')
            if p in omitted or p == root/'SHA256SUMS' or p.name == '.DS_Store':
                continue
            if p.is_dir():
                yield from walk(p)
            else:
                need(p.is_file(), 'non-file package member')
                yield p.relative_to(root).as_posix(), sha(p)
    pairs = sorted(walk(root))
    target = ''.join(v+'  '+k+'\n' for k,v in pairs).encode()
    need((root/'SHA256SUMS').read_bytes() == target, 'changed package')
    return hashlib.sha256(target).hexdigest(), dict(pairs)

def archive_check(file, manifest, entries):
    with zipfile.ZipFile(file) as z:
        ns = [n for n in z.namelist() if not n.endswith('/')]
        tops = {n.partition('/')[0] for n in ns}
        need(len(tops)==1, 'not a one-directory zip')
        top = next(iter(tops))
        want = {top+'/'+k:v for k,v in dict(entries, SHA256SUMS=manifest).items()}
        need(Counter(ns) == Counter(want.keys()), 'archive name inventory')
        for n in ns:
            need(hashlib.sha256(z.read(n)).hexdigest()==want[n], 'archive member mismatch')
    return sha(file)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('package', type=Path)
    parser.add_argument('logs', type=Path)
    parser.add_argument('new_report_dir', type=Path)
    parser.add_argument('--archive', type=Path)
    parser.add_argument('--manifest', required=True, help='independently selected SHA-256 of SHA256SUMS')
    args = parser.parse_args()
    root, logs, out = [p.resolve() for p in (args.package,args.logs,args.new_report_dir)]
    need(sys.platform in ('darwin','linux') and sys.version_info >= (3,10) and __debug__,
         'use unoptimized Python >=3.10 on Darwin or Linux')
    need(root != logs and root not in logs.parents and logs not in root.parents,
         'need distinct package and logs')
    need(not out.exists() and root not in out.parents and logs not in out.parents, 'new side directory required')
    lean = root/'lean'
    digest, entries = inventory(root)
    need(digest == args.manifest, 'selected manifest does not match package')
    need(not any(os.environ.get(var) for var in
                 ('LD_PRELOAD','LD_AUDIT','DYLD_INSERT_LIBRARIES','DYLD_FORCE_FLAT_NAMESPACE')),
         'unexpected loader override')
    report = read(logs/'verified.json')
    need(report['manifest_sha256']==digest, 'report for different sources')
    need(tuple(report[k] for k in ('modules','roots','closure','edges')) == EXPECTED, 'wrong proof revision')
    data = dict(started=now(), platform=platform.system(), machine=platform.machine(),
                manifest_sha256=digest, script_sha256=sha(__file__), rejected=tamper_checks())
    if args.archive:
        data['archive_sha256'] = archive_check(args.archive,digest,entries)
    sys.path.insert(0,str(lean/'checks'))
    import engine, audit, validate
    need(engine.BASE == lean, 'wrong audit project')
    job = engine.Job(logs,report['offline'])
    job.built()
    mods = audit.modules()
    need(set(ROOTS) <= set(mods) and len(mods) == EXPECTED[0], 'module count or root')
    objs = read(logs/'objects.json')
    steps = [json.loads(s) for s in (logs/'steps.jsonl').read_text().splitlines()]
    names = [s['stage'] for s in steps]
    need(names==report['stages'] and len(set(names))==len(names), 'different stage record')
    need({'build','compare','origins','official-origins','leanchecker','fresh',
          'nanoda-main','nanoda-wrongarg','nanoda-wrongtype'}<=set(names), 'missing stage')
    for s in steps:
        log = logs/(s['stage']+'.log')
        rc = 101 if s['stage'] in ('nanoda-wrongarg','nanoda-wrongtype') else 0
        need(s['exit']==rc and s['bytes']==log.stat().st_size and s['sha256']==sha(log),
             'stage log mismatch '+s['stage'])
    data['evidence_sha256'] = {name:sha(logs/name) for name in (
        'objects.json','inputs.json','origins.log','official-origins.log','proof-versions.json',
        'official-versions.json','build.log','compare.log','leanchecker.log','steps.jsonl',
        'verified.json','fresh.log','audit.json','graph/paths.json','export.json','tools.json')}
    data['proof_build'] = built((logs/'build.log').read_text(), mods)
    data['external_build'] = built((logs/'compare.log').read_text(), OFFICIAL)
    print('BUILT', data['proof_build']['built'], 'modules +', *OFFICIAL, flush=True)
    audit.replay((logs/'leanchecker.log').read_text())
    data['versions'] = report['versions']
    need(VERSION in report['versions']['proof']['lean'], 'incorrect Lean build')
    exe, env = argument_env(lean)
    data['executable_sha256'] = sha(exe)
    resolved = paths(lean, env, mods)
    validate.check_paths((logs/'origins.log').read_text(), resolved)
    data['comparison_parts_sha256']=object_parts(lean,resolved,logs)
    need(engine.packages(lean/'spec/official')==read(logs/'official-versions.json'),
         'comparison dependencies changed before replay')
    def intact():
        need(object_parts(lean,resolved,logs)==data['comparison_parts_sha256'],
             'comparison objects changed')
        need(sha(exe) == data['executable_sha256'], 'checker changed')
        need({n:sha(f) for n,f in resolved.items()}==objs, 'different objects')
    intact()
    out.mkdir(parents=True,exist_ok=False)
    put(out/'before.json',data)
    runs=[]
    for mod in ROOTS:
        runs.append(execute(mod,exe,lean,env,out))
        intact()
    job.built()
    need(engine.packages(lean/'spec/official')==read(logs/'official-versions.json'),
         'comparison dependencies changed during replay')
    need(inventory(root)==(digest,entries), 'source changed')
    need(all(sha(logs/n)==h for n,h in data['evidence_sha256'].items()), 'logs changed')
    need(sha(__file__)==data['script_sha256'], 'replay script changed')
    data.update(ended=now(), runs=runs, objects_unchanged=len(resolved),
                status='both full imports replayed')
    put(out/'verified-fresh.json',data)
    print('BOTH FULL REPLAYS PASSED', *ROOTS, len(resolved),'objects unchanged', flush=True)

if __name__ == '__main__':
    main()
