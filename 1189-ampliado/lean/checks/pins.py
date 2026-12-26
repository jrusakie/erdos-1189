"""Exact source and toolchain checks. Adapted from the Erdős 1167 audit.
No git reset, remote update or modification of an existing checkout.
"""
from pathlib import Path
import json, os, re, subprocess as sp
from audit import need,BASE,PROJECT,sha
from bridge import FC
TOOLS={
 'nanoda_lib':('ammkrn/nanoda_lib','7aa17cf6d5aca6a298db935f5a317076db2d1e25'),
 'lean4export':('leanprover/lean4export','076e8e57707e813375e8f9da8bf989799ace9680')}
VERSIONS={
    BASE:('4.34.1','5045d0056413266e57c625dcd7c365b10e377c52'),
    PROJECT:('4.36.0','611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9')}
def output(root,*cmd):
    return sp.check_output(cmd,cwd=root,text=True).strip()
def git(where,*args):
    return output(where,'git','--no-optional-locks','-c','core.hooksPath=/dev/null',
                  '-c','advice.detachedHead=false',*args)
def source(name,folder,url,rev,allow_new=False,local=None):
    need(re.fullmatch(r'[a-zA-Z0-9_-]+',name) and re.fullmatch('[a-f0-9]{40}',rev)
         and url.startswith('https://github.com/'),'bad source pin')
    if not folder.exists():
        need(allow_new,'missing pinned checkout '+name)
        source=url
        if local is not None:
            src=Path(local).resolve()/name
            need(src.is_dir() and git(src,'rev-parse',rev+'^{commit}')==rev,'wrong source for '+name)
            source=str(src)
        folder.mkdir(parents=True)
        git(folder,'init','-q')
        git(folder,'remote','add','origin',url)
        git(folder,'fetch','-q','--no-tags','--depth=1',source,rev)
        git(folder,'checkout','-q','--detach',rev)
    need(not folder.is_symlink() and (folder/'.git').is_dir(),'not a standalone checkout '+name)
    need(git(folder,'rev-parse','HEAD')==rev,'wrong revision '+name)
    need(git(folder,'remote','get-url','origin')==url,'wrong URL '+name)
    need(not git(folder,'status','--porcelain','--untracked-files=normal'),'modified checkout '+name)
    return dict(name=name,commit=rev,tree=git(folder,'rev-parse','HEAD^{tree}'),url=url)
def packages(root,allow_new=False):
    v,c=VERSIONS[root]
    lean=output(root,'lean','--version')
    lake=output(root,'lake','--version')
    need(f'version {v},' in lean and 'commit '+c in lean and
         f'5.0.0-src+{c[:7]}' in lake and f'(Lean version {v})' in lake,'wrong toolchain')
    manifest=json.loads((root/'lake-manifest.json').read_text())
    need(manifest['packagesDir']=='.lake/packages','unexpected dependencies directory')
    rows=[]
    for p in manifest['packages']:
        need(p['type']=='git' and p['subDir'] is None,'unrecognized project')
        rows.append(source(p['name'],root/manifest['packagesDir']/p['name'],p['url'],p['rev'],allow_new))
    if root==PROJECT:
        need(sha(root/'.lake/packages/formal_conjectures/FormalConjectures/ErdosProblems/1189.lean')==FC,
             'wrong upstream file')
    return dict(lean=lean,lake=lake,packages=rows)
def checker(work,name,offline):
    repo,rev=TOOLS[name]
    d=work/name
    need(not d.exists(),'checker workspace already used')
    local=os.getenv('CHECKER_SOURCES')
    need(not offline or local,'offline build needs CHECKER_SOURCES for the two checkers')
    return source(name,d,'https://github.com/'+repo,rev,True,local)
