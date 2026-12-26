"""Independent type-checking of the reachable declarations using Nanoda."""
import sys,os,re,shutil,json
from pathlib import Path
from audit import ALLOWED,IMPORTANT,BASE,need,same,sha,write,roots
from engine import Job,LAKE,RUN
from pins import checker,output
from export import inspect,altered
def versions(job,scratch):
    scratch.mkdir(parents=True,exist_ok=True)
    table={n:checker(scratch,n,job.offline) for n in ('nanoda_lib','lean4export')}
    assertlock=scratch/'nanoda_lib/Cargo.lock'
    table.update(cargo=output(scratch,'cargo','--version'),rustc=output(scratch,'rustc','--version'),
                 cargo_lock=sha(assertlock))
    write(job.dir/'tools.json',table)
    # lean4export targets 4.34.0. Match the olean reader exactly to 4.34.1.
    lib=scratch/'lean4export'
    shutil.copyfile(BASE/'lean-toolchain',lib/'lean-toolchain')
    need(output(lib,'lean','--version')==output(BASE,'lean','--version'),'wrong olean reader')
    job.run('nanoda-build',['cargo','build','--release','--locked','-j','1'],scratch/'nanoda_lib')
    job.run('export-build',[*LAKE,'build','lean4export'],lib)
    need(sha(assertlock)==table['cargo_lock'],'Cargo.lock changed')
    tools={'checker':sha(scratch/'nanoda_lib/target/release/nanoda_bin'),
           'exporter':sha(lib/'.lake/build/bin/lean4export')}
    write(job.dir/'binaries.json',tools)

def emit(job,scratch):
    job.built()
    main=scratch/'main.ndjson'
    tool=scratch/'lean4export/.lake/build/bin/lean4export'
    need(sha(tool)==json.loads((job.dir/'binaries.json').read_text())['exporter'],'exporter changed')
    err=job.run('export',RUN+[tool,'FCBridge','--',*roots()],binary=main)
    need(not err.strip() and main.stat().st_size>0,'empty or failing export')
    print('NDJSON',main.stat().st_size,'bytes',flush=True)

def configuration(tag):
    data=dict(export_file_path=tag+'.ndjson',use_stdin=False,num_threads=1,stack_size_bytes=1073741824,
        permitted_axioms=sorted(ALLOWED),unpermitted_axiom_hard_error=True,
        unsafe_permit_all_axioms=False,nat_extension=True,string_extension=True,
        print_success_message=True,print_axioms=tag=='main')
    if tag=='main':
        data.update(pp_declars=list(IMPORTANT),unknown_pp_declar_hard_error=True,
            pp_output_path='main.pp',pp_to_stdout=False,
            pp_options=dict(all=False,explicit=False,universes=False,notation=True,
                            proofs=False,indent=2,width=140,declar_sep='\n\n'))
    return data

def main_report(log,report,summary):
    need(log.strip()==f"Checked {summary['count']} declarations with no errors",
         'unexpected or empty Nanoda result')
    for n in IMPORTANT:
        need(report.count('theorem '+n+' ')==1,'missing or duplicated printed theorem '+n)
    same(re.findall(r"^axiom (\S+)",report,re.M),{'propext','Quot.sound.{u}','Classical.choice.{u}'},'printed postulates')

def verify_one(job,scratch,tag):
    summary=json.loads((job.dir/'export.json').read_text())
    main=scratch/'main.ndjson'
    need(sha(main)==summary['export_sha256'],'different export')
    bin=scratch/'nanoda_lib/target/release/nanoda_bin'
    need(sha(bin)==json.loads((job.dir/'binaries.json').read_text())['checker'],'changed checker')
    config=configuration(tag)
    dest=job.dir/('nanoda-'+tag+'.json')
    neg=tag!='main'
    env={'RUST_BACKTRACE':'0'}
    if neg:
        bad=scratch/(tag+'.ndjson')
        altered(main,bad,summary[tag])
        mutation=sha(bad)
        need(mutation!=summary['export_sha256'],'identical control')
        (job.dir/(tag+'.sha256')).write_text(mutation+'\n')
    else:
        pp=scratch/'main.pp'
        pp.open('xb').close()
    write(dest,config)
    log=job.run('nanoda-'+tag,[bin,dest],scratch,negative=neg,env=env)
    if neg:
        need('assertion failed: self.def_eq(u, v)' in log and 'declarations with no errors' not in log,
             'wrong rejection '+tag)
        print('REJECTED',tag,'in nanoda',flush=True)
        bad.unlink()
    else:
        main_report(log,pp.read_text(),summary)
        shutil.copyfile(pp,job.dir/'nanoda.pp')
        print('NANODA OK',summary['count'],'declarations with matching inventory',flush=True)

def external(job,scratch):
    versions(job,scratch)
    emit(job,scratch)
    inspect(scratch/'main.ndjson',job.dir)
    for tag in ['main','wrongtype','wrongarg']:verify_one(job,scratch,tag)
if __name__=='__main__':
    job=Job(sys.argv[1],'--offline' in sys.argv)
    scratch=Path(sys.argv[2]).resolve()
    for task in sys.argv[3:]:
        if task=='--offline':continue
        if task in ['versions','emit','external']:globals()[task](job,scratch)
        elif task=='inspect':inspect(scratch/'main.ndjson',job.dir)
        elif task in ['main','wrongtype','wrongarg']:verify_one(job,scratch,task)
        else:raise ValueError('bad task '+task)
