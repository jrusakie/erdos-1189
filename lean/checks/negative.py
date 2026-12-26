"""Well-typed changes to the specification must break the consumer."""
from pathlib import Path
import tempfile,subprocess as sp,sys,json
from bridge import BASE,render,replace
def controls():
    bridge=render()
    cases=[]
    def deq(tag,fn,old,new):
        i=bridge.index('def '+fn+' ')
        src=bridge[i:bridge.index('\n\n',i)]
        src=replace(replace(src,old,new),'def '+fn+' ','noncomputable def '+tag+' ')
        cases.append((tag,src+f'\nexample : {tag} = Erdos1189.{fn} := rfl'))
    deq('perPoint','IsCoveringSet','∃ a : ℕ → ℤ, ∀ z : ℤ','∀ z : ℤ, ∃ a : ℕ → ℤ')
    deq('allowsOne','IsCoveringSet','1 < m','1 ≤ m')
    deq('selfTest','IsIrreducibleCoveringSet','N ⊂ M','N ⊆ M')
    deq('countsLists','irreducibleCount','}.ncard','}.ncard * k.factorial')
    deq('smallest','largestModulus','IsGreatest','IsLeast')
    deq('reciprocalInf','maxReciprocalSum','sSup','sInf')
    deq('tauShift','bbmstTau','+ 2','+ 3')
    for tag,num,old,new in [('halfMin','ii','IsLeast (largestModulus k)','Membership.mem (largestModulus k)'),
                             ('weakenEquiv','i','~[atTop]','=O[atTop]'),
                             ('lowerSum','iii','=Θ[atTop]','=O[atTop]'),
                             ('divisorsOne','iv','filter (1 < ·)','filter (0 < ·)')]:
        key='theorem erdos_1189.parts.'+num
        i=bridge.index(key+' ')
        decl=bridge[i:bridge.index('\n\n',i)]
        cases.append((tag,replace(replace(decl,key,'example'),old,new)))
    # These are consumers of proved results. They must reject
    # a different exponent, order of quantifiers or charged object.
    cases.extend([
        ('everyPower',"""open Erdos1189.Sieved Real in
example : ∀ a : ℕ, 0 < a → ∀ᶠ k : ℕ in atTop,
    log k * |((Erdos1189.erdos_1189.parts.ii.answer k).1:ℝ)/k - (1-log 2)⁻¹|^a ≤ 1 ∧
    log k * Logarithmic.rho k ^ a ≤ 1 :=
  Rate.rate"""),
        ('movingScale',"""open Erdos1189.Sieved Erdos1189.Fixed Real in
example (B q m : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ L : ℕ,
    log k ^ B * ((L * (Erdos1189.Sieved.search k).2:ℕ):ℝ) <
      (live (finalStock k) (k+q) m).card :=
  Rate.winning B q m"""),
        ('wholePolynomial',"""open Erdos1189.Sieved Erdos1189.Fixed Real in
example (B a q m L : ℕ) : ∀ᶠ k : ℕ in atTop,
    log k ^ B * ((L * (k^a * Rate.budget k a):ℕ):ℝ) <
      (live (finalStock k) (k+q) m).card :=
  Rate.exterior B a q m L""")])
    cases.extend([
        ('outerOnly',"""open Erdos1189.Sieved Erdos1189.Fixed in
example : ∀ᶠ k : ℕ in atTop,
    (k+1).factorial ≤ (Meter.search k).1.1.2 * (12*Erdos1189.Grid.width k)^k :=
  Meter.literal"""),
        ('repeatLost',"""open Erdos1189.Sieved in
example (I : Finset ℕ) (f : ℕ → Meter.Tally) :
    (Meter.gather I f).2 = 1 + (I.image (fun i => (f i).2)).sum id :=
  Meter.gather_cost I f"""),
        ('winningOnly',"""open Erdos1189.Sieved in
example : ∃ b : ℕ, 0 < b ∧ ∀ L : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ D : Erdos1189.Grid.Mask, Erdos1189.IsIrreducibleCoveringSet D → D.card = k →
    IsLeast (Erdos1189.largestModulus k) (Erdos1189.Transport.Direct.height D) →
    ∀ R : Finset Erdos1189.Grid.Choice,
    (∀ a ∈ Erdos1189.Fixed.allMarks D, (∀ z : ℤ, ∃ d ∈ D, z ≡ a d [ZMOD d]) →
      ∃ w ∈ R, Meter.Symmetry.Related D w a) →
    (Meter.total k * L^k)^b * (Nat.log 2 k)^k < R.card^b :=
  Meter.Symmetry.incidence""")])
    cases.append(('fullHits',r"""open Erdos1189.Sieved Erdos1189.Fixed in
example {D : Erdos1189.Grid.Mask} {ds : List ℕ}
    (h : ∀ i ∈ ds, i ∈ D) (z : ℕ) (a : Erdos1189.Grid.Choice) :
    D \ hitSet ds.toFinset a z ∈ Meter.Point.records D :=
  Meter.Point.occurs h z a"""))
    text='import FCBridge\nopen Filter Asymptotics Pinned1189\n'
    expect={}
    for tag,body in cases:
        text+=body+'\n'
        expect[text.count('\n')]=tag
    return text,expect
def test(dest,cmd):
    src,expected=controls()
    file=dest/'Altered.lean'
    file.write_text(src)
    res=sp.run([*cmd,'--json',str(file)],cwd=BASE,text=True,capture_output=True)
    (dest/'altered.jsonl').write_text(res.stdout)
    if res.returncode!=1 or res.stderr: raise ValueError(f'negative exit {res.returncode} {res.stderr}')
    for msg in map(json.loads,res.stdout.splitlines()):
        if msg['severity']!='error':continue
        row=msg['pos']['line']
        if row not in expected or 'type mismatch' not in msg['data'].lower():
            raise ValueError(f'unexpected diagnostic {row} {msg["data"]}')
        print('REJECTED',expected.pop(row),'type mismatch at',row)
    if expected: raise ValueError(f'accepted mutation(s) {expected}')
if __name__=='__main__':
    test(Path(sys.argv[1]).resolve(),['lean','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false'])
