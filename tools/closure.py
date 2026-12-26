#!/usr/bin/env python3
"""Independent reading of the measured logical graph. No Lean execution and no project imports."""
from array import array
from collections import Counter,deque
import argparse, gzip, hashlib, json, re, sys, time
from pathlib import Path

def need(v, msg):
    if not v:
        raise ValueError(msg)

def pairs(items):
    d=dict(items)
    need(len(d)==len(items),'duplicate JSON key')
    return d

def load(p):
    return json.loads(p.read_bytes(),object_pairs_hook=pairs)

def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1<<18),b''):
            h.update(b)
    return h.hexdigest()

def resources():
    if sys.platform not in ('darwin','linux'): return
    import resource
    rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform=='darwin' else 1024)
    need(rss<300*2**20,'RSS reached 300 MiB, stop this reading')
    need(time.monotonic()-start<60,'reading took 60 s')

def postorder(arcs):
    done=bytearray(len(arcs))
    order=array('I')
    stack=[]
    for i in range(len(arcs)):
        if done[i]:continue
        done[i]=1
        stack.append((i,iter(arcs[i])))
        while stack:
            here,adj=stack[-1]
            for j in adj:
                if not done[j]:
                    done[j]=1
                    stack.append((j,iter(arcs[j])))
                    break
            else:
                order.append(here)
                stack.pop()
    return order

def components(order,rev):
    # Decreasing finish times followed by searches in the transposed graph.
    comp=array('i',[-1])*len(rev)
    parts=[]
    for i in reversed(order):
        if comp[i]!=-1:continue
        c=len(parts)
        comp[i]=c
        group=array('I',[i])
        for x in group:
            for val in rev[x]:
                j=val>>4
                if comp[j]==-1:
                    comp[j]=c
                    group.append(j)
        parts.append(group)
    return comp,parts


ROOT_MAP='61618ccd903711375f43e05c110afe7444a691a69ef0a06daf95561c2686f5ec'
LOCAL_MAP='6564263779493694e4bf1df5ff187647bc0ad46b9c192fe75bda2cc20a587273'
EXPECTED={'Classical.choice','Quot.sound','propext'}

def table(data):
    return ''.join(n+'\t'+','.join(v)+'\n' for n,v in sorted(data.items())).encode('utf-8')

def distribution(data):
    return Counter(','.join(v) or 'none' for v in data.values())

def inventory(e,audit,log):
    # Compare both imported summaries to a separate traversal of the kernel environment.
    records=[json.loads(line,object_pairs_hook=pairs) for line in (e/'steps.jsonl').read_text().splitlines()]
    steps=[step for step in records if step['stage']=='inventory']
    need(len(steps)==1 and steps[0]['exit']==0 and
         steps[0]['sha256']==sha(e/'inventory.log'),'raw inventory')
    raw={}
    tags={}
    kinds={}
    printed=(e/'inventory.log').read_text().splitlines()
    need(printed[-1]=='INVENTORY OK modules=1074 declarations=17132 occurrences=17155 auxiliary=173'
         and len(printed)==17156,'inventory footer')
    for line in printed[:-1]:
        k,m,t,n,tag,s=line.split('\t')
        need(s.startswith('#[') and s.endswith(']') and tag in ('compiler','checked'),'summary')
        v=sorted(s[2:-1].split(', ')) if s[2:-1] else []
        need(v==sorted(set(v)&EXPECTED),'unapproved or duplicate summary at '+n)
        if k=='SHARED':
            need(raw[n]==v and tag==tags[n] and t==kinds[n],'shared mismatch')
            continue
        need(n not in raw and k=='ENTRY','unexpected entry')
        raw[n]=v
        tags[n]=tag
        kinds[n]=t
    need(len(raw)==17132 and {n for n in tags if tags[n]=='compiler'}==set(audit['auxiliary']),
         'compiler inventory')
    need(all(raw[n]==sorted(ax) for n,ax in audit['roots'].items()),'inconsistent Lean summaries')
    rows=log.read_text().splitlines()
    expected=['WALK\tchecked\t16959\t90679\t3669150\t3','WALK\tcompiler\t173\t90852\t3673665\t3']
    need(rows[:2]==expected,'supplementary structural closure size')
    reports={}
    witnesses={}
    for line in rows[2:-1]:
        if line.startswith('VIA\t'):
            seq=line.split('\t')[1:]
            key=(seq[0],seq[-1])
            need(len(seq)>1 and len(seq)==len(set(seq)) and key not in witnesses,'invalid itinerary')
            witnesses[key]=seq
            continue
        mark,tag,n,val=line.split('\t')
        need(mark=='LOCAL' and n not in reports and tags[n]==tag,'unexpected local name '+n)
        ax=val.split(',') if val else []
        need(ax==sorted(set(ax)&EXPECTED) and set(raw[n])<=set(ax),'disallowed or missing axiom '+n)
        reports[n]=ax
    need(set(reports)==set(raw) and hashlib.sha256(table(reports)).hexdigest()==LOCAL_MAP,'local axiom table')
    diff={n for n,v in reports.items() if v!=raw[n]}
    need(set(witnesses)=={(n,a) for n in diff for a in reports[n] if a not in raw[n]},'witness set')
    need(rows[-1]==f'ASSUMPTIONS OK local=17132 differences={len(diff)}','supplementary footer')
    return raw,kinds,reports,witnesses

def structural(axioms,rev,kinds,byname,roles,meta,reports,witnesses,raw,roots):
    # Traverse only the three syntactic edge classes used by the axiom collector.
    # Quotient primitives contribute no outgoing edges to this restricted traversal.
    names=list(byname)
    steps={}
    def included(v):
        return (v&15)<=2 and kinds[v>>4]!='quot'
    for a in sorted(axioms):
        to=array('i',[-1])*len(names)
        to[byname[a]]=-2
        queue=deque([byname[a]])
        while queue:
            b=queue.popleft()
            for v in rev[b]:
                i=v>>4
                if to[i]!=-1 or not included(v):continue
                to[i]=(b<<4)|(v&15)
                queue.append(i)
        steps[a]=to
    for n in meta:
        need([a for a,to in steps.items() if to[byname[n]]!=-1]==reports[n],
             'kernel and structural graph disagree at '+n)
    differences={}
    for (n,a),seq in witnesses.items():
        # Check each edge of the independent (possibly longer) Lean path as well.
        need(n in meta,'unrecorded path outside the graph '+n)
        for x,y in zip(seq,seq[1:]):
            need(any(included(v) and v>>4==byname[x] for v in rev[byname[y]]),
                 'bad structural edge '+x+' -> '+y)
        to=steps[a]
        i=byname[n]
        short=[]
        while to[i]>=0:
            b=to[i]>>4
            short.append([names[i],kinds[i],roles[to[i]&15].decode(),names[b]])
            i=b
        need(names[i]==a and to[i]==-2,'wrong postulate')
        row=differences.setdefault(n,dict(root=n in roots,module=meta[n][0],kind=meta[n][1],
                                          lean_summary=raw[n],reachable=reports[n],paths={}))
        row['paths'][a]=short
    return differences

def writeinfo(file,data):
    with file.open('x') as out:
        json.dump(data,out,sort_keys=True,indent=2)
        out.write('\n')

def examine(e,cli,log,out,lib):
    pin=lib/'checks/roots.tsv'
    need(sha(pin)=='1ed42a51aa99eb0afc51bbda243f0a830017d59b531632d5a3c98d2fb24a06a9','root list')
    proof=load(e/'verified.json')
    audit=load(e/'audit.json')
    paths=load(e/'graph/paths.json')
    claimed=paths['required']
    forbidden=paths['excluded']
    objects=load(e/'objects.json')
    need(not paths['problems'] and len(objects)==1074 and len(claimed)==295 and
         len(forbidden)==250 and set(forbidden)<=set(claimed),'claims missing')
    trace=load(cli/'verified-fresh.json')
    for f in ('verified.json','objects.json','audit.json','graph/paths.json','fresh.log','steps.jsonl'):
        need(sha(e/f)==trace['evidence_sha256'][f],'evidence digest '+f)
    for f in ('nodes.tsv','edges.tsv'):
        need(sha(e/'graph'/(f+'.gz'))==paths['hashes'][f],'graph digest')
    kinds=[]
    meta={}
    byname={}
    types=Counter()
    mods=set()
    axioms=set()
    with gzip.open(e/'graph/nodes.tsv.gz','rt',encoding='utf-8') as f:
        need(next(f)=='name\tmodule\tkind\tlevels\n','node heading')
        for s in f:
            n,m,t,u=s.rstrip('\n').split('\t')
            need(n not in byname and n and m and t and u.isdecimal(),'duplicate or invalid name')
            need(not m.startswith(('FormalConjectures','UpstreamCheck')),'external reference')
            byname[n]=len(byname)
            kinds.append(t)
            mods.add(m)
            types[t]+=1
            if m in objects:meta[n]=(m,t)
            if t=='postulate':axioms.add(n)
    size=len(byname)
    need(types==paths['kinds'] and size==paths['declarations']==proof['closure']==88696,'nodes')
    need(len(meta)==paths['local']==14127 and len(mods)==paths['modules']==3367 and set(objects)<=mods,'modules')
    need(axioms=={'propext','Quot.sound','Classical.choice'}==set(proof['logical_axioms']),'postulates')
    need(set(audit['auxiliary']).isdisjoint(byname) and len(audit['auxiliary'])==173,'compiler auxiliary')
    roots=set()
    for line in pin.read_text().splitlines():
        t,n,m=line.split('\t')
        need(n not in roots and meta.get(n)==(m,t),'root '+n)
        roots.add(n)
    need(roots==set(audit['roots']) and len(roots)==proof['roots']==paths['roots']==8329,'roots')
    needed=set()
    count=0
    for src,row in claimed.items():
        for dst,chain in row['paths'].items():
            need(chain[0]==src and chain[-1]==dst,'path endpoints')
            needed.update((byname[a],byname[b]) for a,b in zip(chain,chain[1:]))
            count+=1
    need(count==12511 and sum(map(len,forbidden.values()))==9203,'path inventory')
    need(sum('Nat.find' in x for x in forbidden.values())==56,'Nat.find exclusions')
    index={k.encode('utf-8'):v for k,v in byname.items()}
    roles=b'type value constructor rule rule-constructor recursor nat-literal str-literal inductive group quotient'.split()
    code={r:i for i,r in enumerate(roles)}
    adj=[array('I') for _ in range(size)]
    rev=[array('I') for _ in range(size)]
    required_edges=len(needed)
    resources()
    edges=0
    with gzip.open(e/'graph/edges.tsv.gz','rb') as f:
        need(next(f)==b'from\trole\tto\n','edge heading')
        for line in f:
            a,r,b=line.rstrip(b'\n').split(b'\t')
            need(r in code,'edge type')
            i,j=index[a],index[b]
            adj[i].append(j)
            rev[j].append((i<<4)|code[r])
            needed.discard((i,j))
            edges+=1
            if not (edges&0xffff):resources()
    need(not needed,'missing witness edge '+str(next(iter(needed),'')))
    need(edges==paths['references']==proof['edges']==3787037,'references')
    del index
    resources()
    order=postorder(adj)
    comp,parts=components(order,rev)
    raw,localtypes,reports,witnesses=inventory(e,audit,log)
    need(all(localtypes[n]==m[1] for n,m in meta.items()),'inconsistent local classification')
    diffs=structural(axioms,rev,kinds,byname,roles,meta,reports,witnesses,raw,roots)
    del rev
    resources()
    # Reachability from the distinguished sources plus one bit for the union of all roots.
    origins=sorted(claimed)
    bit={n:1<<i for i,n in enumerate(origins)}
    star=1<<len(origins)
    incoming=[0]*len(parts)
    post=[0]*len(parts)
    abits={n:1<<i for i,n in enumerate(sorted(axioms))}
    def part(n):
        return comp[byname[n]]
    for n in roots:incoming[part(n)]|=star
    for n,b in bit.items():incoming[part(n)]|=b
    for n,b in abits.items():post[part(n)]|=b
    mass=Counter()
    for c,group in enumerate(parts):
        m=incoming[c]
        need(m&star,'unreachable component')
        mass[m]+=len(group)
        for i in group:
            for j in adj[i]:
                d=comp[j]
                if c!=d:
                    need(c<d,'component ordering')
                    incoming[d]|=m
    for c in reversed(range(len(parts))):
        u=post[c]
        for i in parts[c]:
            for j in adj[i]:u|=post[comp[j]]
        post[c]=u
    resources()
    full={n:[a for a,b in abits.items() if post[part(n)]&b] for n in meta}
    need(all(reports[n]==v for n,v in full.items()),'structural and full graph disagree on a local name')
    rootmap={n:full[n] for n in roots}
    need(hashlib.sha256(table(rootmap)).hexdigest()==ROOT_MAP,'root axiom table')
    diffroots=sorted(n for n,v in diffs.items() if v['root'])
    need(all(diffs[n]['kind'] in ('ind','def') and
             set(diffs[n]['paths'])=={'Classical.choice'} for n in diffroots),
         'new discrepancy on a root')
    allowed={'Erdos1189.Dense.'+s for s in ('Dc.Data.Admissible','Good','Kc.Shared','Kc.Extend',
              'Kl.Input','Kl.Contract','Dc.Data.Admissible.pure','Good.large','Kc.Shared.reg',
              'Kl.Input.card','Dc.Key.digit')}
    allowed.update(['Erdos1189.Transport.Digits.Reached.start','Erdos1189.Transport.Reply.dry'])
    need(set(diffs)<=allowed,'new local discrepancy '+str(set(diffs)-allowed))
    checked=set()
    for n,b in bit.items():
        reachable=sum(c for m,c in mass.items() if b&m)
        need(reachable==claimed[n]['size'],'closure size '+n)
        for x in claimed[n]['paths']:
            need(incoming[part(x)]&b,'required '+n+' -> '+x)
            checked.add(x)
        for x in forbidden.get(n,[]):
            need(not incoming[part(x)]&b,'forbidden '+n+' -> '+x)
            checked.add(x)
    need(checked==set(paths['consumers']),'reverse index')
    for n in checked:
        seen=incoming[part(n)]
        need([a for a in origins if bit[a]&seen]==paths['consumers'][n],'consumers '+n)
    fresh=(e/'fresh.log').read_text().splitlines()
    replayed=[s[9:] for s in fresh if s.startswith('REPLAYED ')]
    need(len(replayed)==len(roots) and set(replayed)==roots,'replay list')
    need(fresh[-1]=='FRESH OK roots=8329 declarations=88696','closure replay footer')
    resources()
    out.mkdir()
    writeinfo(out/'differences.json',diffs)
    (out/'roots.tsv').write_bytes(table(rootmap))
    (out/'local.tsv').write_bytes(table(reports))
    return dict(graph_files=paths['hashes'],reader_sha256=sha(Path(__file__)),
        proof_manifest_sha256=proof['manifest_sha256'],roots=len(roots),root_axioms=distribution(rootmap),
        local_axioms=distribution(reports),local_summary=distribution(raw),
        raw_root_axioms=distribution({n:raw[n] for n in roots}),root_map_sha256=ROOT_MAP,
        local_map_sha256=LOCAL_MAP, differences_sha256=sha(out/'differences.json'),
        discrepancies=len(diffs), root_discrepancies=diffroots, witnessed_omissions=len(witnesses),
        local_differences_by_kind=Counter(d['kind'] for d in diffs.values()),
        assumptions_sha256=sha(log), kernel_reader_sha256=sha(Path(__file__).with_name('assumptions.lean.txt')),
        local_names=len(reports), compiler_only=len(audit['auxiliary']),
        declarations=size, references=edges, local=len(meta), modules=len(mods),
        components=len(parts),largest_component=max(map(len,parts)),
        sources=len(bit),required_paths=count,checked_path_edges=required_edges,
        prohibited_paths=sum(map(len,forbidden.values())),nat_find=56,
        reverse_targets=len(checked),status='GRAPH CONSISTENT',
        scope='Checks recorded syntax, reachability and claims. No new replay or test of logical independence.')


if __name__=='__main__':
    start=time.monotonic()
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('core','cli','assumptions','output'):
        p.add_argument(key,type=Path)
    p.add_argument('--library',type=Path,default=Path(__file__).resolve().parents[1]/'lean')
    args=p.parse_args()
    summary=examine(args.core,args.cli,args.assumptions,args.output,args.library)
    writeinfo(args.output/'graph.json',summary)
    print(json.dumps(summary,indent=2,sort_keys=True))
