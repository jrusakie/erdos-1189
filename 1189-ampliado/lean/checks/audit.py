"""Fail-closed checks for the proof inputs, names, axioms and replay logs."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import re, json
from bridge import BASE, check as check_bridge
from official import generate, PROJECT

HERE=BASE/"checks"
ALLOWED={"propext","Classical.choice","Quot.sound"}
PROOF="Pinned1189.erdos_1189.parts.ii"
IMPORTANT=(PROOF,"Pinned1189.erdos_1189.parts.i","Pinned1189.erdos_1189.parts.iii",
           "Pinned1189.erdos_1189.parts.iv","Erdos1189.minimum_theta",
           "Erdos1189.Transport.accept_value","Erdos1189.Transport.strategies",
           "Erdos1189.Grid.Scalar.scalar_comparison")
PINNED={
    'checks/roots.tsv':'18a2477f833d0f5ef8e39c84f42e74873952ef431d3859c226296abcd7d4024f',
    'lakefile.toml':'2c61f23361d680db0910d50bc7a8db532b824071718df1d22e2419bef0ab2793',
    'lake-manifest.json':'64774a0fd245f23a2a83bda9504ae4ef3ba8520c703597764b7a56473d0a6795',
    'lean-toolchain':'d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b',
    'spec/official/lakefile.toml':'265278fb69e6ce24aabb36f3f638273fe76701e2e843508eaaa7a5805351a0aa',
    'spec/official/lake-manifest.json':'264d54ca796639cc99af67bd9275113496c915377b0b3969e415e4034c1c0909',
    'spec/official/lean-toolchain':'582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a'}
def sha(p):
    h=sha256()
    with Path(p).open('rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):
            h.update(b)
    return h.hexdigest()
def need(ok,msg):
    if not ok: raise ValueError(msg)
def write(path,o):
    Path(path).write_text(json.dumps(o,indent=2,sort_keys=True,ensure_ascii=False)+'\n')
def roots():
    path=HERE/'roots.tsv'
    need(sha(path)==PINNED['checks/roots.tsv'],'root inventory digest changed')
    d={}
    for row in path.read_text().splitlines():
        t,n,m=row.split('\t')
        need(n not in d and t in ('def','thm','ind') and n.strip()==n,'unknown/duplicate root')
        d[n]=(t,m)
    need(len(d)==8101 and tuple(d)[:8]==IMPORTANT,'missing named roots')
    return d
def modules():
    files=[BASE/'Erdos1189.lean',BASE/'FCBridge.lean',*(BASE/'Erdos1189').rglob('*.lean')]
    return {'.'.join(p.relative_to(BASE).with_suffix('').parts):p for p in files}
def same(it,expected,what):
    actual=list(it)
    need(actual,what+' empty')
    need(len(actual)==len(set(actual)),what+' duplicate')
    s,t=set(actual),set(expected)
    need(s==t,what+f' missing {len(t-s)} {sorted(t-s)[:5]} extra {len(s-t)} {sorted(s-t)[:5]}')

# Conservative scan over raw text. Even comments are checked. The word
# "partial" in a descriptive comment is harmless. No partial def is allowed.
BAD=re.compile(r"(?<![\w'!?])(?:sorry|sorryAx|admit|axiom|unsafe|extern|native_decide|bv_decide|"
    r"debug|implemented_by|csimp|skipKernelTC|ofReduceBool|ofReduceNat|trustCompiler|reduceBool|"
    r"reduceNat|addDeclWithoutChecking|initialize|run_cmd|macro|elab|native|partial\s+def)(?![\w'!?])")
def scan(text):
    m=BAD.search(text)
    need(m is None,"forbidden source word "+(m.group() if m else ""))
def inputs():
    for path,s in PINNED.items():
        need(sha(BASE/path)==s,'wrong pin '+path)
    need((PROJECT/'Compare.lean').read_bytes()==generate().encode(),'official comparison changed')
    named=roots()
    files=modules()
    same(files,{m for _,m in named.values()},'modules represented by roots')
    need((BASE/'Check.lean').read_bytes()==('import FCBridge\n\n'+
        ''.join(f'#print axioms {n}\n' for n in named)).encode(),'Check.lean inventory')
    seen=set()
    def visit(m):
        if m in seen:return
        seen.add(m)
        src=files[m].read_text()
        scan(src)
        for t in re.findall(r'(?m)^import +(\S+)',src):
            if t.startswith('Mathlib.'):continue
            need(t in files,'unlisted module '+t)
            visit(t)
    visit('FCBridge')
    same(seen,files,'transitive module imports')
    print('INPUTS OK',len(named),'pinned roots,',len(files),'modules',flush=True)

def axioms(s):
    out={}
    for line in s.splitlines():
        m=re.fullmatch(r"'(.+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",line)
        need(m,'unparsed axiom report '+line[:180])
        n,raw=m.groups()
        need(n not in out,'repeated name '+n)
        ax=(raw or '').split(', ') if raw else []
        need(set(ax)<=ALLOWED,'unexpected postulate '+n)
        out[n]=set(ax)
    same(out,roots(),'axiom output')
    return out

# Independently realized copies of twenty-one identical equation theorems.
# Pin the sorted pairs (theorem, module), including the first occurrence.
COPIES='b647fd0ded046c94ce7801de4987c7587f305ca077a58803f4f94eb5aa68169c'

def inventory(s,axs):
    known=roots()
    allnames={}
    postulates={}
    copies={}
    extra=[]
    lines=s.splitlines()
    need(lines,'empty inventory')
    for line in lines[:-1]:
        marker,mod,t,n,kind,ax=line.split('\t')
        need(mod in modules_set,'bad module '+mod)
        need(t in ('thm','def','ind','ctor','rec','opaque'),'postulate '+n)
        need(ax.startswith('#[') and ax.endswith(']'),'bad axioms')
        a=set(ax[2:-1].split(', ')) if ax!='#[]' else set()
        need(a<=ALLOWED,'forbidden dependency '+n)
        if marker=='SHARED':
            need(n in allnames and n not in known and n.endswith('.eq_1') and
                 allnames[n][0]==t=='thm' and kind=='checked' and postulates[n]==a,
                 'unexpected shared theorem '+n)
            seen=copies.setdefault(n,[allnames[n][1]])
            need(mod not in seen,'repeated module entry '+n)
            seen.append(mod)
            continue
        need(marker=='ENTRY' and n not in allnames,'bad entry '+n)
        allnames[n]=(t,mod)
        postulates[n]=a
        if kind!='checked':
            need(kind=='compiler' and n.endswith('._unsafe_rec') and n not in known,
                 'unexpected compiled auxiliary '+n)
            extra.append(n)
        if n in known:
            need((t,mod)==known[n] and axs[n]==a,'root inconsistency '+n)
    same(known.keys() & allnames.keys(),known,'compiled roots')
    pairs=sorted(n+'\t'+m+'\n' for n,ms in copies.items() for m in ms)
    need(len(copies)==21 and len(pairs)==44 and sha256(''.join(pairs).encode()).hexdigest()==COPIES,
         'wrong shared equation inventory')
    need(lines[-1]==f'INVENTORY OK modules={len(modules_set)} declarations={len(allnames)} occurrences={len(lines)-1} auxiliary={len(extra)}',
         'inventory count')
    need(len(allnames)>len(known),'implausible inventory')
    return allnames,extra,copies

def inventory_test(s,axs):
    good=inventory(s,axs)
    shared=next(row for row in s.splitlines() if row.startswith('SHARED\t'))
    n=shared.split('\t')[3]
    orig=next(row for row in s.splitlines() if row.startswith('ENTRY\t') and row.split('\t')[3]==n)
    altered_test(lambda:inventory(s.replace(shared,orig,1),axs),'duplicate entry','bad entry')
    altered_test(lambda:inventory(s.replace(shared,'SHARED'+orig[5:],1),axs),
                 'same module equation','repeated module entry')
    altered_test(lambda:inventory(s.replace(shared+'\n','',1),axs),
                 'missing shared copy','wrong shared equation inventory')
    other=shared.split('\t')
    other[1]='FCBridge'
    altered_test(lambda:inventory(s.replace(shared,'\t'.join(other),1),axs),
                 'changed equation origin','wrong shared equation inventory')
    return good

def replay(s):
    lines=s.splitlines()
    for line in lines:
        need(line.startswith('replaying '),'unexpected leanchecker output '+line[:180])
    same([l[10:] for l in lines],modules(),'leanchecker replay')
    print('REPLAY OK',len(lines),'modules',flush=True)

def altered_test(f,tag,why):
    try:
        f()
    except ValueError as e:
        need(why in str(e),'different rejection '+str(e))
        print('REJECTED',tag)
    else:
        raise ValueError('mutation accepted '+tag)
def selftest(s):
    good=axioms(s)
    need(good[PROOF]==ALLOWED,'unexpected principal axioms')
    altered_test(lambda:axioms(''),'empty axiom log','empty')
    altered_test(lambda:axioms('\n'.join(s.splitlines()[1:])),
                 'missing first theorem','missing 1')
    altered_test(lambda:axioms(s.replace('propext','notAFoundation',1)),
                 'additional dependency','unexpected postulate')
    altered_test(lambda:axioms(s+s.splitlines()[0]+'\n'),'duplicate result','repeated name')
    for word in ('sorry','admit','axiom','native_decide','debug.skipKernelTC','unsafe','decide +native'):
        altered_test(lambda:scan('def bad := '+word),word,'forbidden source word')
    return good

modules_set=set(modules())
if __name__=='__main__':
    import sys
    inputs()
    if len(sys.argv)>1:
        a=selftest(Path(sys.argv[1]).read_text())
        d,aux,copies=inventory_test(Path(sys.argv[2]).read_text(),a)
        print('ALL LOCAL AXIOMS OK',len(a),len(d),len(aux),len(copies))
