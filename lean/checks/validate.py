"""Recheck the modules, both bridges and the reachable logical DAG."""
from pathlib import Path
import json,re,sys
from audit import (BASE,PROJECT,ALLOWED,IMPORTANT,modules,need,write,inputs,sha,same,
                   selftest,inventory_test,altered_test,replay,roots)
from engine import Job,LAKE,RUN,LEAN,PY,packages
from bridge import PROOFS,DEFS
from graph import graph

def check_paths(raw,expected):
    rows={}
    for line in raw.splitlines():
        bits=line.split('\t',2)
        need(len(bits)==3 and bits[0]=='ORIGIN','unexpected module resolution log')
        name,location=bits[1:]
        need(name not in rows,'duplicate module resolution '+name)
        rows[name]=Path(location)
    same(rows,expected,'module origins')
    for n,p in expected.items():
        need(p.is_file() and p.resolve()==p and rows[n]==p,
             'wrong resolved object '+n)
    return rows

def origins(job,base,tag,expected):
    raw=job.run(tag,LEAN+['--run',BASE/'checks/Origins.lean',*sorted(expected)],base)
    check_paths(raw,expected)
    altered_test(lambda:check_paths(raw.replace('.olean','.different',1),expected),
                 tag+' altered path','wrong resolved object')
    print('ORIGINS OK',tag,len(expected),flush=True)

def checks(job):
    job.built()
    log=job.dir
    lib=BASE/'.lake/build/lib/lean'
    origins(job,BASE,'origins',{m:(lib/Path(*m.split('.'))).with_suffix('.olean') for m in modules()})
    a=job.run('axioms',LEAN+['Check.lean'])
    vals=selftest(a)
    inv=job.run('inventory',LEAN+['checks/Inventory.lean'])
    names,aux,copies=inventory_test(inv,vals)
    write(log/'audit.json',dict(roots={n:sorted(q) for n,q in vals.items()},
          declarations=len(names),auxiliary=aux,shared_equations=copies,
          occurrences=len(names)+sum(len(ms)-1 for ms in copies.values())))
    print('AXIOMS OK',len(vals),'roots,',len(names),'local declarations,',len(aux),'compiler only.',flush=True)
    s=job.run('trials',LEAN+['checks/Trials.lean'])
    same(re.findall('^OK (.+)$',s,re.M),[
         'affine','shallow triangular failure','global minimum','global catalogue',
         'multiplicity','fresh deletions','short witness','profile',
         'domain and first winner','all independent flags',
         'two simultaneous deletions','executable minimum',
         'forced cascade','first absent partition','rejected child after preselection',
         'sieved minimum and charge',
         'projected slots and fresh flags','rapid minimum before drop','rapid minimum after drop',
         'pruned initial failure','pruned before drop','pruned after drop',
         'repeated charges','metered minimum'],
         'executable checks')
    s=job.run('negative',RUN+PY+['checks/negative.py',log])
    from negative import controls
    same(re.findall('^REJECTED (\\w+) type mismatch at \\d+$',s,re.M),controls()[1].values(),'mutated goals')
    s=job.run('leanchecker',RUN+['leanchecker','-v','Erdos1189','FCBridge'])
    replay(s)
    altered_test(lambda:replay(''),'empty replay','empty')
    altered_test(lambda:replay('\n'.join(s.splitlines()[:-1])),'one missing module','missing 1')
    job.built()

def fresh(job,work):
    job.built()
    data=work/'graph'
    data.mkdir(exist_ok=False,parents=True)
    job.run('fresh',LEAN+['checks/Fresh.lean'],env={'ERDOS1189_GRAPH':str(data)})
    return reconcile(job,work)

def reconcile(job,work):
    log=job.dir
    a=json.loads((log/'audit.json').read_text())
    return graph(work/'graph',log/'fresh.log',log/'graph',a['auxiliary'])

def comparison(raw):
    eq=['UpstreamCheck.eq_'+d.replace('.','_') for d in [*DEFS,*(p.split()[0] for p in PROOFS)]]
    old=['Erdos1189.erdos_1189.'+p.split()[0] for p in PROOFS]
    rows=re.findall(r"'((?:UpstreamCheck|Erdos1189)\.[^']+)' depends on axioms: \[([^]]*)\]",raw)
    same((n for n,_ in rows),eq+old,'external statement checks')
    d={n:q.split(', ') for n,q in rows}
    for n in eq: need(set(d[n])<=ALLOWED,'unexpected equality dependency '+n)
    for n in old:need(set(d[n])==ALLOWED|{'sorryAx'},'upstream placeholder control '+n)
    print('EXTERNAL STATEMENT OK',len(eq),'definitional equalities and',len(old),'controls')
    return d

def official(job):
    inputs()
    need(not (PROJECT/'.lake/build').exists(),'external check needs a clean project')
    pins=job.deps(PROJECT,'official')
    f=PROJECT/'.lake/packages/formal_conjectures/.lake/build/lib/lean/FormalConjectures/ErdosProblems/1189.olean'
    need(not f.exists(),'external check requires removal of cached 1189 module in dedicated dependency copy')
    log=job.run('compare',[*LAKE,'build','Compare'],PROJECT)
    need('Build completed successfully' in log and f.is_file() and
         (PROJECT/'.lake/build/lib/lean/Compare.olean').is_file(),'incomplete external target')
    origins(job,PROJECT,'official-origins',{'FormalConjectures.ErdosProblems.1189':f,
            'Compare':PROJECT/'.lake/build/lib/lean/Compare.olean'})
    d=comparison(log)
    write(job.dir/'official.json',d)
    need(pins==packages(PROJECT),'external dependency changed')
    inputs()

PY_TESTS={'check_folded':('folded35','PASS folded height 35, all sizes and minimum at nine.'),
          'check_packed':('packed6','PASS binary orbits, threshold and two-sided optimum.'),
          'check_tape':('tape6','PASS both program identities and a nonzero entry.'),
          'check_sweep':('sweep6','PASS one vector for all heights through 24 and sizes through six.'),
          'check_cross':('cross6','PASS matching profiles and two exclusion vectors.'),
          'check_modular':('modular6','PASS modular recovery and signed minimum at six.'),
          'check_spectrum':('spectrum12','PASS exact recovery from eleven graphs.'),
          'check_patterns':('signed6','PASS exact minimum via two signed triples.'),
          'check_stream':('stream6','PASS streaming certificates from both partitions.'),
          'check_fixed':('fixed6','PASS fixed scans, every deletion and the first two minima.'),
          'check_sieved':('sieved','PASS sieved optima, the downward jump and every branch.'),
          'check_direct':('direct6','PASS direct witness and lower certificate from box 28.'),
          'check_peel':(None,'PASS incidences, lifts and all 32 subfamilies of D12.'),
          'check_catalogue':(None,'Catalogue and single-tree rejection OK'),
          'check_minimax':(None,'Minimax, spectra and simultaneous minima OK'),
          'check':('basis8','PASS all arithmetic and transfer regressions.'),
          'check_scalar':(None,'PASS 128 subpools, least degrees and placements'),
          'check_positive':('pair6','DETECTED premature pruning.'),
          'check_adaptive':('bracket6','PASS one short cover + one noncover suffice at 23.'),
          'check_wide':('wide6','PASS external labels, odd capacities, two colours, binary carries and rounding.'),
          'check_fusion':(None,'PASS budget 5 (length, representatives, placements)')}
def sieve_counts(raw):
    def unique(pairs):
        need(len(dict(pairs))==len(pairs),'duplicate sieve field')
        return dict(pairs)
    expected=dict(lists=77,negative=411,nodes=59,pairs=198,positive=346,singles=120)
    data=json.loads(raw,object_pairs_hook=unique)
    need(data==expected and all(type(n) is int for n in data.values()),'wrong sieve counts')
    return data

def examples(job):
    files={}
    for name,(dst,marker) in PY_TESTS.items():
        cmd=PY+[name+'.py']
        if dst:
            p=job.dir/(dst+'.json')
            need(not p.exists(),'old example')
            cmd.append(p)
        log=job.run(name,cmd,BASE.parent/'python')
        need(marker in log,'missing example result '+name)
        if dst:
            files[p.name]=sha(p)
            need(json.loads(p.read_bytes()),'empty example '+name)
        if name=='check_wide':
            need('DETECTED empty success without a final witness.' in log,
                 'missing empty witness rejection')
        if name=='check_fixed':
            for marker in ('PASS center counters, global ranks, conflicts and a changed deleted mark.',
                           'DETECTED independent exteriors at a cut.',
                           'PASS matching subdivision against all children of the test interval.',
                           'DETECTED frozen marks and simultaneous use of separate flags.'):
                need(marker in log,'missing '+marker)
            d=json.loads(p.read_bytes())
            need(d['list']==[2,3,4,6,8,12,24] and d['result']['m']==24 and
                 {v['ignore'] for v in d['witnesses']}=={None,3,4,6,8,12,24},'bad fixed example')
        if name=='check_sieved':
            for marker in ('PASS all positive witnesses and all 411 distinct negative lists.',
                           'DETECTED unproved negative flag.','DETECTED uncovered point.',
                           'DETECTED wrong charge.','DETECTED wrong component scans.',
                           'DETECTED wrong component heights.','DETECTED wrong component starts.',
                           'DETECTED wrong component kernel calls.',
                           'DETECTED wrong component failed large scans.',
                           'DETECTED wrong rejected starts.',
                           'PASS pruned search including large failed scans at 6, 8 and 9.'):
                need(marker in log,'missing '+marker)
            d=json.loads(p.read_bytes())
            need([(r['k'],r['m'],r['charge']) for r in d['runs']]==
                 [(6,24,33),(8,36,219),(9,30,95)] and len(d['scans'])==77,'sieved examples')
            need([(r['k'],r['m'],r['charge'],r['stats']['failed large scans']) for r in d['pruned']]==
                 [(6,24,33,1),(8,36,207,3),(9,30,89,2)],'pruned examples')
            answer=job.run('read_sieved',PY+['verify_sieved.py',p],BASE.parent/'python')
            need(sha(p)==files[p.name],'sieve evidence changed during reading')
            counts=sieve_counts(answer)
            changed=json.dumps(dict(counts,nodes=counts['nodes']+1))
            altered_test(lambda:sieve_counts(changed),'wrong sieve node count','wrong sieve counts')
        if name=='check_stream':
            need('PASS consecutive heights and independent fresh deletions.' in log,
                 'missing consecutive pool test')
        if name=='check_folded':
            for reason in ['bad product 1/1','failed identity needed/3','failed identity complete pattern']:
                need('DETECTED '+reason in log,'missing rejection '+reason)
        if name=='check_packed':
            need('PASS nested spaces on every mask.' in log,'missing flag comparison')
            for reason in ['repeated label','wrong task','failed identity essential/4']:
                need('DETECTED '+reason in log,'missing rejection '+reason)
        if name=='check':
            for s in ['I=1 m=12 M=12 R=4/3','I=4 m=24 M=24 R=17/12',
                      'I=15 m=36 M=48 R=35/24','I=65 m=36 M=96 R=14/9',
                      'DETECTED fixed residues','DETECTED IsLeast','DETECTED dropping the last bit',
                      'DETECTED loss of the common binary position','DETECTED duplicate label',
                      'DETECTED merging equal counts','DETECTED choosing residues per point',
                      'Layer test d=4 s=2 p=3','Layer test d=4 s=2 p=6','DETECTED unblocked divisor']:
                need(s in log,'missing regression '+s)
    print('PYTHON CROSS-CHECKS OK',len(PY_TESTS),flush=True)
    return files

if __name__=='__main__':
    job=Job(sys.argv[1],'--offline' in sys.argv)
    work=Path(sys.argv[2]).resolve()
    for task in sys.argv[3:]:
        if task=='--offline':continue
        if task in ['fresh','reconcile']:globals()[task](job,work)
        elif task in ['checks','examples','official']:globals()[task](job)
        else:raise ValueError('bad task '+task)
