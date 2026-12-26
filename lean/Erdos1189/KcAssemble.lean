import Erdos1189.KcLearn

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

open Dc.Data

variable {t : Dc.Data} {a : Selector} {m : Script} {l h : ℕ}
    {c : Word} {n p : ℕ → Word}

theorem Assigned.panel (ask : Assigned t a m l none) (ht : Sound t a)
    (pay : Checks t a m) (cov : Covers (m.rows t a))
    (seen : ∀ q ∈ t.M, Learned t a m q (c q) (n q) (p q))
    (allowed : h ∈ m.seat a l none) :
    Panel t a m.core h (m.W a h) (bars (m.F a) (n a.q0)) (m.letters a h) p := by
  have base := (seen _ ht.base).forces.toCommon
  refine ⟨openAt_lb pay.zmain ht.reg_size.le _ _,base.fc,
    fun q hq => (seen _ hq).forces.inj,
    fun q hq => openAt_lb (pay.main q hq) (ht.marker_big hq).le _ _,?_⟩
  intro z hz w hw safe
  obtain ⟨u,hu⟩ := base.available ht z
  have sh : Shared t a m z u w := by
    refine ⟨openAt_lt hz,fun i hi => ⟨(hu _ hi).1,(hu _ hi).2.1⟩,?_⟩
    intro q hq
    refine ⟨openAt_lt (hw _ hq),?_⟩
    intro i hi hit
    have forced := (seen _ hq).forces
    obtain ⟨ne,same⟩ := forced.value i hi _ _ hit
    have e := base.unique forced.toCommon i hi
    exact safe _ hq _ hi ((hu _ hi).2.2 (fun eq => ne (eq.trans e))) same
  exact (ask.run ht pay cov allowed sh ⟨hz,hw⟩).2

theorem Assigned.main_full (ask : Assigned t a m l none) (ht : Sound t a)
    (pay : Checks t a m) (cov : Covers (m.rows t a))
    (seen : ∀ q ∈ t.M, Learned t a m q (c q) (n q) (p q)) :
    m.hub.card = a.H - 1 ∧ m.zmain.card = a.Z - t.V.card ∧
    (∀ q ∈ t.M, (m.marker q).card = q - t.V.card) ∧
    ∃ h g, Rigid t a m.core h g := by
  have base := (seen _ ht.base).forces.toCommon
  have all (h : ℕ) (allowed : h ∈ m.seat a l none) : (m.W a h).card = t.V.card := by
    have op := ask.panel ht pay cov seen allowed
    exact (congrArg Finset.card (op.whole ht pay.core base.vs base.sub)).trans base.vs
  obtain ⟨hub,reg⟩ := pay.selection_full ht (main_mem _) pay.zmain all
  obtain ⟨h,hh⟩ := pay.open_seat ht (main_mem _) l
  obtain ⟨exactM,g,rig⟩ := (ask.panel ht pay cov seen hh).fill ht pay.core
  exact ⟨hub,reg,fun q hq => (openAt_eq (pay.main q hq) (ht.marker_big hq).le
    (exactM q hq)).1,h,g,rig⟩

theorem Checks.full (pay : Checks t a m) (ht : Sound t a)
    (cov : Covers (m.rows t a)) : Full (a.plan t) (m.rows t a) := by
  obtain ⟨unary,assigned⟩ := pay.allocate ht cov
  have every (q : ℕ) (hq : q ∈ t.M) : ∃ c n g, Learned t a m q c n g := by
    obtain ⟨l,hl⟩ := assigned _ (test_mem.mpr hq)
    exact hl.learn ht pay cov hq
  choose! c n g seen using every
  obtain ⟨l,hl⟩ := assigned _ (main_mem _)
  obtain ⟨hub,reg,main,k,p,rig⟩ := hl.main_full ht pay cov seen
  have sw : Full (a.switches t) (m.switches t a) :=
    full_add (full_add (full_block unary) (full_block hub))
      (full_sum fun _ hq => full_block (seen _ hq).check)
  have both : Full (a.registers t) (m.registers t a) :=
    full_sum fun i hi => full_add
      (full_block ((seen _ ht.base).shared pay hi ht.base).1)
      (full_sum fun q hq => full_block ((seen _ hq).shared pay hi hq).2)
  have tests : Full (∑ q ∈ t.M, a.trial t q) (m.tests t a) :=
    full_sum fun q hq =>
      full_add (full_add (full_block (seen _ hq).reg)
        (full_block (seen _ hq).marker)) (full_block (seen _ hq).test)
  have core : Full (a.main t) (m.main t a) :=
    full_add (full_block reg) (full_sum fun _ hq => full_block (main _ hq))
  have gates : Full (a.gates t) (m.gates t a) :=
    full_sum fun _ hv => full_block (rig.gates _ hv)
  rw [layout]
  exact full_add (full_add (full_add (full_add (full_add (full_add sw both) tests) core) gates)
    rig.wire) (full_sum fun _ hv => full_sum (rig.terms _ hv))

theorem Sound.needs (ht : Sound t a) : Needs (a.plan t) := by
  intro R pay cov
  obtain ⟨m,rfl,pm⟩ := parse pay
  exact pm.full ht cov

end
end Erdos1189.Dense.Kc
