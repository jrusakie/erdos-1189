#!/usr/bin/env python3
"""Bind a clean M1 export to the measured sources. This is not a kernel check."""
from pathlib import Path
import hashlib, json, os, re, sys

PREVIOUS = '9134fb2410a8f7e896f6a1e2354c42086cd1b2618ba70899cb96d794ca1b326d'
ZIP = '3be069c6b18d3e19c516b4d2e02e1a4c1844a7a2aba07237b2ae654a39f932f9'
TITLES = {'paper/'+s+'.tex' for s in ('1189', 'opening', 'rate', 'filters', 'meter')}
PDF = {'paper/'+s+'.pdf' for s in ('1189', 'rate', 'filters', 'meter')}
DOC = {'README.md','NOTICES.md'}
EXTRA = {'CITATION.cff','REPRODUCIBILITY.md','.github/workflows/lean.yml',
         'paper/author.tex','paper/decoding.tex','provenance/measured.sha256',
         'provenance/paper-edits.json','tools/continuity.py','tools/replay.py',
         'tools/reproduce.py','tools/report.py','tools/inspect.lean.txt',
         'tools/closure.py','tools/assumptions.lean.txt'}

def need(cond, message):
    if not cond:
        raise ValueError(message)

def hashbytes(b):
    return hashlib.sha256(b).hexdigest()

def sha(f):
    return hashbytes(f.read_bytes())

def lines(pairs):
    return ''.join(f'{v}  {n}\n' for n,v in sorted(pairs.items())).encode()

def entries(manifest):
    pairs = {}
    for pair in manifest.read_text().splitlines():
        v,n = pair.split('  ',1)
        need(re.fullmatch('[a-f0-9]{64}',v) and n not in pairs and n and
             not Path(n).is_absolute() and '..' not in Path(n).parts, 'bad inventory member')
        pairs[n] = v
    need(lines(pairs) == manifest.read_bytes(), 'wrong encoding or order')
    return pairs

def select(pairs, test):
    d = {n:v for n,v in pairs.items() if test(n)}
    need(d, 'empty selection')
    return dict(count=len(d), sha256=hashbytes(lines(d)))

def source_set(root):
    tab = {}
    for f in root.rglob('*'):
        need(not f.is_symlink(), 'unexpected symlink '+str(f))
        if f.is_dir():
            need(f.name not in ('.git','.lake','__pycache__'), 'require a clean source export')
        else:
            need(f.is_file(), 'special file')
            n = f.relative_to(root).as_posix()
            if n != 'SHA256SUMS':
                tab[n] = sha(f)
    return tab

def prove(root):
    current = root/'SHA256SUMS'
    before = root/'provenance/measured.sha256'
    need(sha(before)==PREVIOUS, 'wrong measured manifest')
    old, new = entries(before), entries(current)
    need(new==source_set(root), 'current export differs from the inventory')
    need(len(old)==1218 and set(old)|EXTRA==set(new) and not set(old)&EXTRA,
         'unexpected additions or losses')
    changed = {n for n in old if old[n]!=new[n]}
    need(changed==TITLES|PDF|DOC, 'unexpected changes '+str(changed^(TITLES|PDF|DOC)))
    edits = json.loads((root/'provenance/paper-edits.json').read_bytes())
    need(set(edits)=={Path(n).name for n in TITLES}, 'incorrect edit list')
    for n in TITLES:
        text = (root/n).read_text()
        for change in reversed(edits[Path(n).name]):
            a,b = change['original'],change['current']
            need(text.count(b)==1 and b and a and a!=b, 'ambiguous edit '+n)
            text = text.replace(b,a)
        need(hashbytes(text.encode())==old[n], 'could not reconstruct '+n)
    common = set(old)-changed
    need(all(new[n]==old[n] for n in common), 'digest mismatch')
    stable = lambda n: n.startswith(('lean/','python/')) or n in {'verify.py','paper/five.py'}
    groups = dict(proof_and_checks=stable,
                  lean_sources=lambda n: n.startswith('lean/') and n.endswith('.lean'),
                  lean_tree=lambda n: n.startswith('lean/'),
                  retained_tex=lambda n: n.startswith('paper/') and n.endswith('.tex'),
                  byte_identical=lambda n:n in common)
    need(set(n for n in new if stable(n)) <= common, 'extra proof or test')
    groups = {k:select(old,p) for k,p in groups.items()}
    need(groups['lean_sources']['count']==1080 and groups['proof_and_checks']['count']==1157,
         'unexpected Lean or controller inventory')
    return dict(measured_archive_sha256=ZIP, measured_manifest_sha256=PREVIOUS,
                current_manifest_sha256=sha(current), current_count=len(new), previous_count=len(old),
                groups=groups, changes=sorted(changed), additions=sorted(EXTRA),
                recovered_tex=sorted(TITLES), new_mathematics='paper/decoding.tex',
                new_mathematics_sha256=new['paper/decoding.tex'])

if __name__=='__main__':
    need(len(sys.argv)==2, 'pass a clean exported directory')
    print(json.dumps(prove(Path(sys.argv[1]).resolve()),sort_keys=True,indent=2))
