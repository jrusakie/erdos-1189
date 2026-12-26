import Erdos1189.KcSwitch
import Erdos1189.KcPanel

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

variable {t : Dc.Data} {a : Selector} {m : Script} {l q c : ℕ}

theorem Assigned.probe (ask : Assigned t a m l (some q)) (ht : Sound t a) (pay : Checks t a m)
    (cov : Covers (m.rows t a)) (hq : q ∈ t.M) (hc : c ∈ m.seat a l (some q)) :
    Probe t.V.card a.U (m.F a) (m.G a q) (m.V a q c) (m.R a q c) (m.T a q c) := by
  refine ⟨ht.many,fun i hi => ht.index_size i (mem_range.mp hi),
    fun i hi => (pairs_card _ _ _).trans (pay.forbid i hi),
    fun i hi => (pairs_card _ _ _).trans (pay.share i hi q hq),
    (pairs_card _ _ _).trans ((atLetter_card _ _ _).trans (pay.test q hq)),
    openAt_lb (pay.reg q hq) ht.reg_size.le _ _,
    openAt_lb (pay.marker q hq) (ht.marker_big hq).le _ _,?_⟩
  intro z hz u hu x hx
  by_contra! no
  obtain ⟨w,sh,eq⟩ := pay.complete ht (openAt_lt hz) hu (openAt_lt hx) no.2
  have ok : m.Permit t a z w (some q) c := by
    refine ⟨hz,?_,?_⟩ <;> rw [eq]
    · exact hx
    exact no.1
  cases (ask.run ht pay cov hc sh ok).1

structure Learned (t : Dc.Data) (a : Selector) (m : Script)
    (q c : ℕ) (n g : Word) : Prop where
  forces : Forced t.V.card a.U (m.F a) (m.G a q) (m.V a q c) (m.R a q c) (m.T a q c) n g
  check : (m.check q).card = a.Hq q - 1
  reg : (m.trial q).reg.card = a.Z - t.V.card
  marker : (m.trial q).marker.card = q - t.V.card
  test : (m.trial q).test.card = t.V.card

theorem Assigned.learn (ask : Assigned t a m l (some q)) (ht : Sound t a) (pay : Checks t a m)
    (cov : Covers (m.rows t a)) (hq : q ∈ t.M) :
    ∃ c n g, Learned t a m q c n g := by
  have each (c : ℕ) (hc : c ∈ m.seat a l (some q)) := (ask.probe ht pay cov hq hc).force
  have all (c : ℕ) (hc : c ∈ m.seat a l (some q)) :
      (m.V a q c).card = t.V.card := by
    obtain ⟨_,_,f⟩ := each _ hc
    exact f.vs
  obtain ⟨check,reg⟩ := pay.selection_full ht (test_mem.mpr hq) (pay.reg _ hq) all
  obtain ⟨c,hc⟩ := pay.open_seat ht (test_mem.mpr hq) l
  obtain ⟨n,g,f⟩ := each _ hc
  refine ⟨c,n,g,f,check,reg,(openAt_eq (pay.marker q hq) (ht.marker_big hq).le f.rs).1,
    Nat.le_antisymm (pay.test q hq) ?_⟩
  exact f.ts.ge.trans ((pairs_card _ _ _).trans (atLetter_card _ _ _))

variable {n g : Word}

theorem Learned.shared (h : Learned t a m q c n g) (pay : Checks t a m)
    {i : ℕ} (hi : i ∈ range t.V.card) (hq : q ∈ t.M) :
    (m.forbid i).card = t.V.card - 1 ∧ (m.share i q).card = a.U i - 1 := by
  have f : (m.F a i).card = t.V.card - 1 := by
    rw [h.forces.proj _ hi,card_line,h.forces.fc _ hi]
  exact ⟨Nat.le_antisymm (pay.forbid _ hi) (f.ge.trans (pairs_card _ _ _)),
    Nat.le_antisymm (pay.share _ hi _ hq) ((h.forces.gc _ hi).ge.trans (pairs_card _ _ _))⟩

theorem Common.available {V : Scope} (base : Common t.V.card a.U (m.F a) V n)
    (ht : Sound t a) (z : ℕ) :
    ∃ u : Word, ∀ i ∈ range t.V.card, u i < a.U i ∧ (z,u i) ∉ m.F a i ∧
      (u i ≠ n i → z ∈ bars (m.F a) n i) := by
  refine ⟨fun i => if z ∈ bars (m.F a) n i then (if n i = 0 then 1 else 0) else n i,?_⟩
  intro i hi
  have := ht.index_size i (mem_range.mp hi)
  have := ht.many
  have := base.legal _ hi
  dsimp only
  by_cases on : z ∈ bars (m.F a) n i
  · have ne : (if n i = 0 then 1 else 0) ≠ n i := by split <;> omega
    rw [ite_eq_left on,base.proj _ hi,mem_line]
    exact ⟨by split <;> omega,fun e => ne e.2,fun _ => on⟩
  rw [ite_eq_right on]
  exact ⟨by assumption,fun h => on (mem_bars.mpr h),fun n => False.elim (n rfl)⟩

end
end Erdos1189.Dense.Kc
