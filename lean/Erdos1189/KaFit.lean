import Erdos1189.KaTotals

/-! Exact cardinality with the new stock. The sum of the two adjusted
leaf quotas is still charged inside the controls, hence the same
product of shifted axes and the same window as in DaCover. -/
namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {v T : Scope} {W : Stock} {ε : ℝ} {k low : ℕ}

theorem SetUp.Hpos (h : r.SetUp) : 0 < (r.z.height:ℝ) := by
  exact_mod_cast (show 0 < r.z.height from pow_pos h.field.pos _)

theorem SetUp.several (h : r.SetUp) (w : r.Window ε) (u : ε < 1 / 100000000) :
    ∃ v ∈ r.paired, ∃ t ∈ r.paired, v ≠ t := by
  have p := w.pairs
  have hp := h.Hpos
  have non : r.paired.Nonempty := by
    by_contra neg
    rw [bulk,not_nonempty_iff_eq_empty.mp neg,sum_empty,Nat.cast_zero] at p
    linarith
  obtain ⟨v,hv⟩ := non
  refine ⟨v,hv,?_⟩
  by_contra! e
  have eq : r.paired = {v} := eq_singleton_iff_unique_mem.mpr ⟨hv,fun _ a => (e _ a).symm⟩
  rw [bulk,eq,sum_singleton] at p
  linarith only [p,w.tiny _ hv,mul_lt_mul_of_pos_right u hp,hp]

theorem SetUp.lower_price (h : r.SetUp) (w : r.Window ε) (u : ε < 1 / 100000000)
    (sw : r.Small W) (l : low ≤ r.z.n^2)
    (lo : (1-Real.log 2 - 2*ε)*(r.z.height:ℝ) ≤ (k:ℝ)) :
    r.price W low r.z.star + r.basePrice ≤ k + r.weightSum r.z.star := by
  have cost := (h.cap.lowCost sw low l).2
  have fee := h.price_bound
  have bulk := (h.bulk_price w.room).1
  let R := r.z.n^(600*r.z.D-1)
  have aux : r.price W low r.z.star + r.basePrice ≤
      r.fullValue + (7 + r.z.V.card*2) * R := by
    unfold fullValue R
    rw [show 7+r.z.V.card*2 = 1+(6+r.z.V.card*2) by omega,add_mul,one_mul]
    omega
  have hor := mul_le_mul_of_nonneg_right w.overhead (Nat.cast_nonneg R)
  have he : (r.z.height:ℝ) = r.z.n*(R:ℝ) := by
    have e : r.z.height = r.z.n*R := by
      unfold Layout.height R
      rw [←pow_succ',Nat.sub_add_cancel (by have := h.ge; omega)]
    exact_mod_cast e
  rw [mul_assoc,←he] at hor
  have aux' := Nat.cast_le (α:=ℝ) |>.mpr aux
  have bulk' := Nat.cast_le (α:=ℝ) |>.mpr bulk
  push_cast at aux' bulk'
  rw [←Nat.cast_le (α:=ℝ)]
  push_cast
  linarith only [w.upper,lo,hor,aux',bulk',w.pairs,mul_lt_mul_of_pos_right u h.Hpos,h.Hpos]

theorem SetUp.upper_price (h : r.SetUp) (w : r.Window ε)
    (sw : r.Small W) (l : low ≤ r.z.n^2) (hi : (k:ℝ) ≤ (1-Real.log 2 - ε)*(r.z.height:ℝ))
    (hv : v ∈ r.paired) (ht : T ∈ r.paired) :
    k + r.value r.z.star v + r.value r.z.star T ≤ r.price W low r.z.star := by
  apply le_trans _ (h.cap.lowCost sw low l).1
  rw [←Nat.cast_le (α:=ℝ)]
  push_cast
  change _ ≤ (r.fullValue:ℝ)
  linarith only [w.lower,w.tiny _ hv,w.tiny _ ht,hi]

theorem SetUp.choose (h : r.SetUp) (w : r.Window ε) (u : ε < 1 / 100000000)
    (sw : r.Small W) (l : low ≤ r.z.n^2)
    (lo : (1-Real.log 2 - 2*ε)*(r.z.height:ℝ) ≤ (k:ℝ))
    (hi : (k:ℝ) ≤ (1-Real.log 2 - ε)*(r.z.height:ℝ)) :
    ∃ d : Choice, r.Running d ∧ r.price W low d = k := by
  obtain ⟨v,hv,t,ht,ne⟩ := h.several w u
  exact h.fill w.room hv ht ne (h.lower_price w u sw l lo) (h.upper_price w sw l hi hv ht)

end Rig
end
end Erdos1189.Dense
