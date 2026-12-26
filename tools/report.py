#!/usr/bin/env python3
"""Build a readable index of the evidence. Never promote an inputs-only run."""
from pathlib import Path
import argparse, hashlib, json, os, re, sys

def need(ok,text):
    if not ok:
        raise ValueError(text)

def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for part in iter(lambda: f.read(1<<20),b''):
            h.update(part)
    return h.hexdigest()

def read(p):
    return json.loads(p.read_bytes())

def clean_records(folder,name,expect):
    records=[json.loads(line) for line in (folder/name).read_text().splitlines()]
    names=[s['stage'] for s in records]
    need(names==expect and len(names)==len(set(names)), 'unexpected stages')
    for s in records:
        log=folder/(s['stage']+'.log')
        bad=s['stage'] in ('nanoda-wrongtype','nanoda-wrongarg')
        need(s['exit']==(101 if bad else 0) and s['bytes']==log.stat().st_size and
             sha(log)==s['sha256'], 'status/length/hash '+s['stage'])
    return records

def assess(d,data):
    status=read(d/'status.json')
    data['execution']=status
    need(status['exit']==0,'driver did not finish successfully')
    c=read(d/'checkout.json')
    for a,b in [('requested_commit','checked_commit'),('requested_tree','checked_tree'),
                ('requested_manifest','manifest_sha256')]:
        need(c[a]==c[b], 'different '+b)
    need(c['initial_lake_dirs']==c['initial_oleans']==0 and c['clean_export'] and c['clean_checkout'],
         'dirty build')
    need(c['manifest_sha256']==sha(d/'sources.sha256') and c['lean_sha256']==sha(d/'lean.sha256')
         and c['git_blobs_sha256']==sha(d/'git-blobs.tsv'), 'wrong inventory')
    data['checkout']=c
    scope=read(d/'continuity.json')
    need(c['files']==1+scope['current_count']==1233 and
         scope['current_manifest_sha256']==c['manifest_sha256'] and
         scope['groups']['lean_sources']==dict(count=c['lean_sources'], sha256=c['lean_sha256']),
         'continuity mismatch')
    data['inputs']=scope
    stages=['inputs'] if status['inputs_only'] else ['inputs','control','example','additional','assumptions','closure']
    data['processes']=clean_records(d,'outer.jsonl',stages)
    if status['inputs_only']:
        return 'INPUTS ONLY'
    combined(d/'core',d/'cli',c['manifest_sha256'],status['offline'],data)
    submitted_graph(d/'core',d/'cli',d,data)
    return 'COMPLETE'

def submitted_graph(core,cli,d,data):
    """Bind the additional transitive checks to the logs, tables and tools used."""
    graph=d/'closure'
    g=read(graph/'graph.json')
    tools=Path(__file__).resolve().parent
    need(read(d/'closure.log')==g and g['status']=='GRAPH CONSISTENT','graph status')
    need(g['proof_manifest_sha256']==read(core/'verified.json')['manifest_sha256'] and
         g['reader_sha256']==sha(tools/'closure.py') and
         g['kernel_reader_sha256']==sha(tools/'assumptions.lean.txt') and
         g['assumptions_sha256']==sha(d/'assumptions.log'),'graph sources or reader')
    need(g['root_map_sha256']==sha(graph/'roots.tsv') and
         g['local_map_sha256']==sha(graph/'local.tsv') and
         g['differences_sha256']==sha(graph/'differences.json'),'axiom table integrity')
    need((g['roots'],g['local'],g['local_names'],g['compiler_only'],g['declarations'],g['references'],
          g['sources'],g['required_paths'],g['prohibited_paths'],g['nat_find'],g['reverse_targets'])==
         (8329,14127,17132,173,88696,3787037,295,12511,9203,56,2809),'wrong graph scope')
    need(g['graph_files']==read(core/'graph/paths.json')['hashes'] and
         all(sha(core/'graph'/(n+'.gz'))==v for n,v in g['graph_files'].items()),'different graph')
    detail=read(graph/'differences.json')
    need(len(detail)==g['discrepancies'] and sorted(n for n,v in detail.items() if v['root'])==
        g['root_discrepancies'] and sum(len(v['paths']) for v in detail.values())==g['witnessed_omissions'],
        'different omissions')
    end=read(d/'after.json')
    need(end['unchanged'] and end['local']==1074 and end['comparison']==4 and
         end['objects_sha256']==sha(core/'objects.json') and
         end['cli_sha256']==sha(cli/'verified-fresh.json'),'post-audit object check')
    data.update(graph=g,postaudit=end)

def combined(core,extra,manifest,offline,data):
    """Also usable to audit core and CLI logs without claiming a Git checkout or CI run."""
    a=read(core/'verified.json')
    b=read(extra/'verified-fresh.json')
    need(a['manifest_sha256']==b['manifest_sha256']==manifest,'mixed versions')
    need(b['script_sha256']==sha(Path(__file__).with_name('replay.py')), 'replay runner mismatch')
    need((a['roots'],a['closure'],a['edges'],a['local'],a['occurrences'],a['compiler_only'])==
         (8329,88696,3787037,17132,17155,173),'different inventory')
    need(b['versions']==a['versions'] and b['status']=='both full imports replayed','different replay')
    need(b['proof_build']['names']==sorted(read(core/'objects.json')) and
         b['external_build']['names']==['Compare','FormalConjectures.ErdosProblems.1189'],
         'build coverage')
    need(read(extra/'before.json')=={k:v for k,v in b.items() if k not in
         {'runs','objects_unchanged','ended','status'}},'preflight changed')
    need(all(sha(core/n)==v for n,v in b['evidence_sha256'].items()),'core evidence changed')
    need(a['modules']==b['proof_build']['built']==b['objects_unchanged']==1074 and
         b['external_build']['built']==2,'incomplete build')
    need([s['module'] for s in b['runs']]==['Erdos1189','FCBridge'],'missing imports')
    for s in b['runs']:
        m=s['module']
        f=extra/(m+'.log')
        need(s==read(extra/(m+'.json')) and s['exit']==0 and s['sha256']==sha(f) and
             s['argv']==['leanchecker','-v','--fresh',m] and s['threads']==1 and
             s['executable_sha256']==b['executable_sha256'] and s['bytes']==f.stat().st_size and
             s['seconds']>0 and s['rss']>0 and
             f.read_text().splitlines()==['replaying '+m+' with --fresh'], 'replay '+m)
    coresteps=clean_records(core,'steps.jsonl',a['stages'])
    need(a['offline']==offline,'mode mismatch')
    for tag in ('proof-mathlib','official-mathlib'):
        need((tag in a['stages'])== (not offline), 'incorrect cache steps')
    need(read(core/'tools.json')['cargo_lock']=='b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2',
         'unexpected Cargo.lock')
    need(set(a['logical_axioms'])=={'Classical.choice','Quot.sound','propext'},'different axioms')
    need(all(n in a['stages'] for n in ('build','compare','fresh','leanchecker','nanoda-main',
         'negative','nanoda-wrongtype','nanoda-wrongarg')), 'incomplete controls')
    need(len(a['tests'])==21 and len(a['certificates'])==16 and len(a['negative_types'])==18,
         'wrong checks')
    trials=re.findall('^OK (.+)$',(core/'trials.log').read_text(),re.M)
    need(len(set(trials))==len(trials)==24,'unexpected trial list')
    need(all(sha(core/p)==v for p,v in a['certificates'].items()),'example changed')
    data.update(core=a, core_stages=coresteps, cli=b['runs'], trials=trials, checker_sha256=b['executable_sha256'],
                build_jobs=b['proof_build']['jobs'], external_jobs=b['external_build']['jobs'],
                tools=read(core/'tools.json'), platform=read(core/'platform.json'))

def show(data):
    parts=['# Erdős 1189 · verification record','', '**'+data['status']+'**','']
    if data.get('error'):
        parts += ['The run is incomplete. Inspect the raw logs and process exits.', '',data['error'],'']
    if 'checkout' in data:
        c=data['checkout']
        parts += ['| Selection | Observed value |','|---|---|']
        for k in ('checked_commit','checked_tree','manifest_sha256','files','lean_sources','lean_sha256',
                  'initial_lake_dirs','initial_oleans'):
            parts.append('| '+k+' | `'+str(c[k])+'` |')
        parts += ['', 'The selected commit, tree and manifest match the requested values.','']
    if data['status']=='INPUTS ONLY':
        parts += ['Only source identity and input checks ran. No proof verification was requested.','']
    if data['status']!='COMPLETE':
        return '\n'.join(parts)
    a=data['core']
    parts+=[f"{a['modules']} project modules built from source ({data['build_jobs']} Lake jobs). "
            f"The specification and Compare were built separately ({data['external_jobs']} jobs).",
            '',f"{a['roots']} pinned declarations, {a['local']} distinct local declarations, "
            f"{a['closure']} declarations and {a['edges']} references in the logical closure.",
            '', 'Allowed logical axioms are '+', '.join(a['logical_axioms'])+'.',
            '', 'The ordinary checker covered the local modules. Fresh.lean and Nanoda covered the logical closure. '
                'Two further Lean invocations started with empty environments and replayed the root imports.',
            '', 'Transitive tables for all local names and all roots are in closure/. '
                f"Of the imported Lean summaries, {data['graph']['discrepancies']} local names "
                f"({len(data['graph']['root_discrepancies'])} pinned roots) omit reachable axioms. "
                'Each discrepancy has an explicit path. Only the three allowed axioms are reachable. '
                'These are syntactic dependencies, not minimal assumptions.',
            '', '24 Lean trials, 18 changed consumers, 21 Python test drivers and 16 certificate files. '
                'The two corrupted Nanoda inputs must exit with status 101.',
            '', 'External dependencies came from '+('explicit local seeds.' if a['offline'] else
                'pinned source checkouts and the official Mathlib cache steps.'),
            '', 'Process RSS is from wait4. The per-stage RSS field in the core log is cumulative over reaped children. '
                'Group statistics can include other processes.',
            '', '| Process | Exit | Seconds | RSS |','|---|---:|---:|---:|']
    for x in data['processes']+data['cli']:
        name=x['stage'] if 'stage' in x else 'leanchecker --fresh '+x['module']
        parts.append(f"| {name} | {x['exit']} | {x['seconds']} | {x['rss']} {x['rss_unit']} |")
    parts+=['','SHA-256 digests of the logs and reports are in EVIDENCE.sha256.',
            'These are local or CI checks. The paper-only arguments require separate review.','']
    return '\n'.join(parts)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('reports',type=Path)
    parser.add_argument('--require-full',action='store_true')
    args=parser.parse_args()
    d=args.reports.resolve()
    d.mkdir(exist_ok=True,parents=True)
    data={'status':'INCOMPLETE'}
    try:
        data['status']=assess(d,data)
    except Exception as e:
        data['error']=str(e)
    with (d/'report.json').open('x') as out:
        json.dump(data,out,sort_keys=True,indent=2)
        out.write('\n')
    body=show(data)
    with (d/'REPORT.md').open('x') as out:
        out.write(body)
    print(body)
    files=sorted(f for f in d.rglob('*') if f.is_file())
    need(all(not f.is_symlink() for f in files),'symbolic link in evidence')
    with (d/'EVIDENCE.sha256').open('x') as out:
        for f in files:
            out.write(sha(f)+'  '+f.relative_to(d).as_posix()+'\n')
    if data['status']=='INCOMPLETE' or args.require_full and data['status']!='COMPLETE':
        raise SystemExit(1)

if __name__=='__main__':
    main()
