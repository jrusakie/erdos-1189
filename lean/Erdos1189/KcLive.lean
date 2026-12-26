import Erdos1189.KcInstall

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

open Dc.Data

@[simp] theorem match_triple {p q r : ℕ} {x y : Word} :
    Match {p,q,r} x y ↔ x p = y p ∧ x q = y q ∧ x r = y r := by simp [Match]

variable {t : Dc.Data} {a : Selector} {m : Script} {l z : ℕ} {k : Gate → ℕ}
    {u w : Word} {y : Word}

theorem Tuned.switches (tu : Tuned t a m l k)
    (yl : y a.L = l) (yk : ∀ j ∈ positions t, y (a.gate j) = k j) :
    Avoids (m.switches t a) y := by
  refine avoid_add.mpr ⟨avoid_add.mpr ⟨avoid_paint.mpr (safe_of_spare ?_),
    avoid_paint.mpr (openAt_safe ?_)⟩,avoid_sum.mpr fun q hq => avoid_paint.mpr (openAt_safe ?_)⟩
  · rw [yl]; exact tu.free
  · change y (a.gate none) ∈ _
    rw [yl,yk _ (main_mem _)]
    exact tu.allowed _ (main_mem _)
  change y (a.gate (some q)) ∈ _
  rw [yl,yk _ (test_mem.mpr hq)]
  exact tu.allowed _ (test_mem.mpr hq)

theorem Shared.registers (sh : Shared t a m z u w)
    (yz : y a.Z = z) (yu : ∀ i ∈ range t.V.card, y (a.U i) = u i)
    (yw : Match t.M y w) : Avoids (m.registers t a) y := by
  refine avoid_sum.mpr fun i hi => avoid_add.mpr ⟨avoid_paint.mpr ?_,
    avoid_sum.mpr fun q hq => avoid_paint.mpr ?_⟩
  · intro x hx hit
    obtain ⟨e,f⟩ := match_pair.mp hit
    exact (sh.us i hi).2 (pair_mem.mpr ⟨x,hx,e.symm.trans yz,f.symm.trans (yu i hi)⟩)
  intro x hx hit
  obtain ⟨e,f⟩ := match_pair.mp hit
  exact (sh.markers _ hq).2 i hi
    (pair_mem.mpr ⟨x,hx,e.symm.trans (yu i hi),f.symm.trans (yw q hq)⟩)

theorem Permit_safe
    (ok : ∀ j ∈ positions t, m.Permit t a z w j (k j))
    (yz : y a.Z = z) (yk : ∀ j ∈ positions t, y (a.gate j) = k j)
    (yw : Match t.M y w) : Avoids (m.tests t a + m.main t a) y := by
  refine avoid_add.mpr ⟨avoid_sum.mpr ?_,?_⟩
  · intro q hq
    have eq : y (a.Hq q) = k (some q) := yk _ (test_mem.mpr hq)
    obtain ⟨v,r,tst⟩ := ok _ (test_mem.mpr hq)
    refine avoid_add.mpr ⟨avoid_add.mpr ⟨avoid_paint.mpr (openAt_safe ?_),
      avoid_paint.mpr (openAt_safe ?_)⟩,avoid_paint.mpr ?_⟩
    · rw [eq,yz]; exact v
    · rw [eq,yw q hq]; exact r
    intro x hx hit
    obtain ⟨b,s,d⟩ := match_triple.mp hit
    exact tst (pair_mem.mpr ⟨x,atLetter_mem.mpr ⟨hx,b.symm.trans eq⟩,
      s.symm.trans yz,d.symm.trans (yw q hq)⟩)
  have eq : y a.H = k none := yk _ (main_mem _)
  obtain ⟨v,p⟩ := ok _ (main_mem _)
  refine avoid_add.mpr ⟨avoid_paint.mpr (openAt_safe ?_),avoid_sum.mpr fun q hq =>
    avoid_paint.mpr (openAt_safe ?_)⟩
  · rw [eq,yz]; exact v
  rw [eq,yw q hq]; exact p q hq

theorem Tuned.live (tu : Tuned t a m l k) (ht : Sound t a) (pay : Checks t a m)
    (cov : Covers (m.rows t a)) (sh : Shared t a m z u w)
    (ok : ∀ j ∈ positions t, m.Permit t a z w j (k j)) :
    Trace t m.core (fun x => x a.H = k none ∧ x a.q0 = w a.q0) w := by
  intro x vx av
  obtain ⟨y,vy,slot,yw,old,primes⟩ :=
    ht.install vx (tu.valid sh) (fun q hq => (sh.markers _ hq).1)
  have yz : y a.Z = z := slot .reg trivial
  have yk (j : Gate) (hj : j ∈ positions t) : y (a.gate j) = k j := by
    cases j with
    | none => exact slot .main trivial
    | some q => exact slot (.test q) (test_mem.mp hj)
  have sw := tu.switches (y:=y) (slot .switch trivial) yk
  have reg := sh.registers yz (fun i hi => slot (.index i) (mem_range.mp hi)) yw
  obtain ⟨tests,main⟩ := avoid_add.mp (Permit_safe ok yz yk yw)
  have front := avoid_add.mpr ⟨avoid_add.mpr ⟨avoid_add.mpr ⟨sw,reg⟩,tests⟩,main⟩
  by_contra miss
  refine (show Avoids (m.rows t a) y from ?_) (cov y vy)
  refine avoid_add.mpr ⟨avoid_add.mpr ⟨avoid_add.mpr ⟨front,avoid_sum.mpr fun v hv =>
    avoid_paint.mpr ?_⟩,wire_preserve old primes av⟩,avoid_sum.mpr fun v hv =>
      avoid_sum.mpr fun S hs => ?_⟩
  · intro b hb e
    obtain ⟨l,q,g⟩ := match_triple.mp e
    exact miss (Or.inl ⟨v,hv,b,hb,⟨l.symm.trans (slot .main trivial),
      q.symm.trans (yw _ ht.base)⟩,(old (.gate v) hv).symm.trans g⟩)
  rintro ⟨b,hb,e⟩
  apply miss
  refine Or.inr ⟨v,hv,S,hs,b,hb,?_,?_⟩
  · intro p hp
    obtain ⟨bp,mp⟩ := mem_inter.mp hp
    exact (yw p mp).symm.trans (e p bp)
  intro p hp
  exact (primes p (ht.outside hv hs (pay.core.row hv hs hb) hp)).symm.trans (e p (mem_sdiff.mp hp).1)

end
end Erdos1189.Dense.Kc
