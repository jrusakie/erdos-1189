import Erdos1189.KaFit

/-! Placement of the selectors. Register and switch primes are
explicitly excluded from terminal multipliers. Test gates lie in
a gap above all type gates. Index primes lie below all used markers. -/
namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig

structure Placed (r : Rig) (s : Selector) : Prop where
  good : r.SetUp
  many : 3 ≤ r.z.V.card
  base : s.q0 ∈ r.z.Q
  L : Bounds r.z.n s.L 4 5
  Z : Bounds r.z.n s.Z 4 5
  sep : s.L ≠ s.Z
  outL : s.L ∈ r.z.L
  outZ : s.Z ∈ r.z.L
  main : s.H = s.Hq 0
  gates : ∀ q ≤ r.z.n, Bounds r.z.n (s.Hq q) (200*r.z.D) (200*r.z.D+1)
  hinj : ∀ p ≤ r.z.n, ∀ q ≤ r.z.n, s.Hq p = s.Hq q → p = q
  index : ∀ i < r.z.V.card, s.U i ∈ r.z.M ∧ s.U i ∈ r.z.L ∧ 2*r.z.V.card < s.U i
  uinj : ∀ i < r.z.V.card, ∀ j < r.z.V.card, s.U i = s.U j → i = j
  room : ∀ q ∈ r.z.Q, r.z.V.card + (∑ i ∈ range r.z.V.card, s.U i) < q

variable {r : Rig} {s : Selector} {d : Choice} {q i : ℕ}

theorem SetUp.Qprime (h : r.SetUp) (hq : q ∈ r.z.Q) : q.Prime ∧ q ≤ r.z.n :=
  h.valid.fixed q (r.z.Qsub hq)

theorem SetUp.Qcard (h : r.SetUp) : r.z.Q.card ≤ r.z.n := by
  have sub : r.z.Q ⊆ Icc 1 r.z.n := fun _ hq =>
    mem_Icc.mpr ⟨(h.Qprime hq).1.pos,(h.Qprime hq).2⟩
  simpa using card_le_card sub

theorem Placed.u (h : r.Placed s) (hi : i < r.z.V.card) :
    (s.U i).Prime ∧ s.U i ≤ r.z.n :=
  h.good.valid.fixed _ (h.index i hi).1

theorem Placed.H (h : r.Placed s) : Bounds r.z.n s.H (200*r.z.D) (200*r.z.D+1) := by
  rw [h.main]
  exact h.gates _ (Nat.zero_le _)

theorem Placed.Hq (h : r.Placed s) (hq : q ∈ r.z.Q) :
    Bounds r.z.n (s.Hq q) (200*r.z.D) (200*r.z.D+1) :=
  h.gates _ (h.good.Qprime hq).2

theorem Placed.located (h : r.Placed s) (d : Choice) :
    Located r.z.n r.z.D r.z.M (r.activeData d) s := by
  have ge := h.good.ge
  refine ⟨ge,h.good.field.scale,?_,?_,?_,?_,?_,h.L.site (by decide),h.Z.site (by decide),
    h.H,?_,?_⟩
  · change r.z.V.card ≤ r.z.n
    have := h.good.largeN
    omega
  · rw [active_marks]; exact h.good.Qcard
  · rw [active_marks]; exact h.base
  · rw [active_marks]
    exact fun q hq => ⟨r.z.Qsub hq,h.good.Qprime hq⟩
  · exact fun _ hi => ⟨(h.index _ hi).1,h.u hi⟩
  · rw [active_marks]; exact fun _ hq => h.Hq hq
  · exact fun _ hv => Bounds.site (b:=200*r.z.D-6) (h.good.high.gbounds _ hv) (by omega)

theorem Placed.switch (h : r.Placed s) : r.z.Q.card + 1 < s.L := by
  have en : 2*r.z.n ≤ r.z.n^4 := by
    refine (Nat.mul_le_mul_right _ h.good.field.scale).trans ?_
    rw [←sq]
    exact Nat.pow_le_pow_right h.good.field.pos (by decide)
  exact lt_of_le_of_lt (by have := h.good.Qcard; have := h.good.field.scale; omega) h.L.2.1

theorem Placed.reg (h : r.Placed s) : r.z.V.card < s.Z :=
  lt_of_le_of_lt ((show r.z.V.card ≤ r.z.n by have := h.good.largeN; omega).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)) h.Z.2.1

end Rig
end
end Erdos1189.Dense
