"""Read lean4export 3.1.0, match the logical graph and prepare two targeted
negative controls. Adapted from the Erdős 1167 checks for the proof of (ii).
One declaration's type, or one application argument, changes in the DAG.
No altered declaration is used for any positive result.
"""
from pathlib import Path
from array import array
import json,re,copy,shutil,gzip
from audit import ALLOWED,PROOF,roots,need,same,sha,write
from graph import compact
from pins import VERSIONS,BASE

def decls(x):
    if 'inductive' in x:
        for group,kind in [('types','ind'),('ctors','ctor'),('recs','rec')]:
            for o in x['inductive'][group]:
                yield kind,o
    elif set(x).isdisjoint({'ie','il','in','meta'}):
        need(len(x)==1,'bad declaration')
        (k,v),=x.items()
        need(k in ('thm','opaque','def','axiom','quot'),'unknown format '+k)
        yield ('postulate' if k=='axiom' else k),v

def kids(x):
    for k,fields in (('lam',('type','body')),('forallE',('type','body')),('letE',('type','value','body')),
                     ('app',('fn','arg')),('proj',('struct',)),('mdata',('expr',))):
        if k in x: return [x[k][field] for field in fields]
    need(not set(x).isdisjoint({'bvar','sort','const','natVal','strVal'}),'unknown expression')
    return []

def inspect(source,logs):
    work=source.parent
    names={0:''}; offsets=array('Q')
    false=None; theorem=None; theoremOffset=None
    declarations={}
    pos=0
    with source.open('rb') as f:
        for line in f:
            start=pos; pos+=len(line)
            if b'"ie":' in line:
                offsets.append(start)
                if false is None and b'"const":' in line:
                    x=json.loads(line)
                    if names[x['const']['name']]=='False': false=x['ie']
                continue
            if b'"il":' in line: continue
            x=json.loads(line)
            if start==0:
                meta=x['meta']
                v,c=VERSIONS[BASE]
                need(meta['format']['version']=='3.1.0' and meta['lean']['version']==v
                     and meta['lean']['githash']==c,'wrong export version '+str(meta))
                continue
            if 'in' in x:
                k=x.get('str',x.get('num'))
                prefix=names[k['pre']]
                name=str(k.get('str',k.get('i')))
                need(x['in'] not in names,'duplicate name ID')
                names[x['in']]=prefix+'.'+name if prefix else name
                continue
            for kind,o in decls(x):
                n=names[o['name']]
                need(n not in declarations,'duplicate declaration '+n)
                need(not o.get('isUnsafe',False) and o.get('safety','safe')=='safe','untrusted '+n)
                declarations[n]=(kind,len(o['levelParams']))
                if kind=='postulate': need(n in ALLOWED,'forbidden postulate '+n)
                if n==PROOF: theorem=x; theoremOffset=start
    same((n for n,(t,_) in declarations.items() if t=='postulate'),ALLOWED,'export axioms')
    pins=roots()
    for n,(t,_) in pins.items():
        need(n in declarations and declarations[n][0]==t,'export missing root '+n)
    expected={}
    with gzip.open(logs/'graph/nodes.tsv.gz','rt') as f:
        next(f)
        for line in f:
            n,m,t,z=line.rstrip('\n').split('\t')
            # Lean prints literal name components in guillemets if needed.
            n=n.replace('«','').replace('»','')
            need(n not in expected,'ambiguous rendered name '+n)
            expected[n]=(t,int(z))
    same(declarations,expected,'export vs graph')
    for n,d in declarations.items():need(d==expected[n],'different kind/level count '+n)
    need(false is not None and theorem is not None,'missing control reference')
    need(theorem['thm']['type']!=false,'type control already False')
    with source.open('rb') as f:
        def at(j):
            f.seek(offsets[j])
            v=json.loads(f.readline())
            need(v['ie']==j,'nonconsecutive expression IDs')
            return v
        v=at(theorem['thm']['value']); arity=0
        while 'lam' in v:
            arity+=1; v=at(v['lam']['body'])
        inner=at(v['app']['fn'])
        i=v['ie']; j=inner['app']['arg']
        app=at(inner['app']['fn'])['const']
        need(arity==2 and names[app['name']]=='Erdos1189.erdos_1189.parts.ii' and
             at(v['app']['arg'])['bvar']==0 and at(j)['bvar']==1 and j<i,
             'wrong argument mutation shape')
    bad=copy.deepcopy(theorem); bad['thm']['type']=false
    wrong=copy.deepcopy(v); wrong['app']['arg']=j
    affected=set(); changed=[]
    with source.open('rb') as f:
        f.seek(offsets[i])
        for line in f:
            if b'"il":' in line or b'"in":' in line:continue
            x=json.loads(line)
            if 'ie' in x:
                if x['ie']==i or not affected.isdisjoint(kids(x)):affected.add(x['ie'])
            else:
                for kind,o in decls(x):
                    if not affected.isdisjoint([o['type'],o.get('value'),*(r['rhs'] for r in o.get('rules',[]))]):
                        changed.append(names[o['name']])
    need(changed==[PROOF],'argument control affects '+repr(changed))
    inv=work/'nanoda.names'
    inv.write_text(''.join(f'{n}\t{k}\t{l}\n' for n,(k,l) in sorted(declarations.items())))
    compact(inv,logs/'nanoda.names.gz')
    summary={'metadata':meta,'roots':len(pins),'count':len(declarations),'expressions':len(offsets),
      'inventory_sha256':sha(inv),'export_sha256':sha(source),'bytes':source.stat().st_size,
      'wrongtype':{'target':PROOF,'old':theorem['thm']['type'],'new':false,
                   'offset':theoremOffset,'replacement':bad},
      'wrongarg':{'target':PROOF,'expression':i,'old':v['app']['arg'],'new':j,'bvar_before':0,'bvar_after':1,
                  'affected':changed,'offset':offsets[i],'replacement':wrong}}
    write(logs/'export.json',summary)
    print('EXPORTED',len(declarations),'declarations with',len(pins),'roots, matched names, kinds and levels.')
    print('Both controls affect',PROOF,'only.')
    return summary

def altered(src,target,change):
    offset=change['offset']
    with src.open('rb') as f,target.open('xb') as g:
        left=offset
        while left:
            buf=f.read(min(1<<20,left))
            need(buf,'short input')
            g.write(buf);left-=len(buf)
        old=json.loads(f.readline()); new=change['replacement']
        if 'thm' in old:old['thm']['type']=new['thm']['type']
        else:old['app']['arg']=new['app']['arg']
        need(old==new,'alteration changed other fields')
        g.write(json.dumps(new,separators=(',',':'),ensure_ascii=False).encode()+b'\n')
        shutil.copyfileobj(f,g,1<<20)
