import Erdos1189.DaTotals

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

def fullValue (r : Rig) := r.z.total r.z.star

structure Window (r : Rig) (ε : ℝ) : Prop where
  lower : (1-Real.log 2 - ε/2)*(r.z.height:ℝ) ≤ r.fullValue
  upper : (r.fullValue:ℝ) ≤ (1-Real.log 2 + ε)*(r.z.height:ℝ)
  pairs : (r.z.height:ℝ)/200000 ≤ r.bulk
  tiny : ∀ v ∈ r.paired, (r.value r.z.star v:ℝ) ≤ (ε/8)*(r.z.height:ℝ)
  room : r.width
  overhead : (7+(r.z.V.card:ℝ)*2) ≤ ε*r.z.n

variable {ε : ℝ} {k low : ℕ}

theorem Ready.Hpos (h : r.Ready) : 0 < (r.z.height:ℝ) := by
  exact_mod_cast (show 0 < r.z.height from pow_pos h.field.pos _)

theorem Window.several (w : r.Window ε) (h : r.Ready) (u : ε < 1 / 100000000) :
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

theorem Window.lower_price (w : r.Window ε) (h : r.Ready) (u : ε < 1 / 100000000)
    (l : low ≤ r.z.n^2)
    (lo : (1-Real.log 2 - 2*ε)*(r.z.height:ℝ) ≤ (k:ℝ)) :
    r.cost low r.z.star + r.basePrice ≤ k + r.weightSum r.z.star := by
  have cost := (h.cap.lowCost low l).2
  have fee := h.price_bound
  have bulk := (h.bulk_price w.room).1
  let R := r.z.n^(600*r.z.D-1)
  have aux : r.cost low r.z.star + r.basePrice ≤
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

theorem Window.upper_price (w : r.Window ε) (h : r.Ready)
    (l : low ≤ r.z.n^2) (hi : (k:ℝ) ≤ (1-Real.log 2 - ε)*(r.z.height:ℝ))
    (hv : v ∈ r.paired) (ht : T ∈ r.paired) :
    k + r.value r.z.star v + r.value r.z.star T ≤ r.cost low r.z.star := by
  apply le_trans _ (h.cap.lowCost low l).1
  rw [←Nat.cast_le (α:=ℝ)]
  push_cast
  change _ ≤ (r.fullValue:ℝ)
  linarith only [w.lower,w.tiny _ hv,w.tiny _ ht,hi]

theorem Window.build (w : r.Window ε) (h : r.Ready)
    (u : ε < 1 / 100000000) (l : low ≤ r.z.n^2)
    (lo : (1-Real.log 2 - 2*ε)*(r.z.height:ℝ) ≤ (k:ℝ))
    (hi : (k:ℝ) ≤ (1-Real.log 2 - ε)*(r.z.height:ℝ))
    (stock : Reserve r.z.n r.z.M r.z.height) (tr : Transfer r.z low)
    (critical : ∀ t : Dc.Data, t.Sound → Critical t.plan) :
    ∃ A, IsIrreducibleCoveringSet A ∧ A.card = k ∧ ∀ x ∈ A, x ≤ r.z.height := by
  obtain ⟨v,hv,t,ht,ne⟩ := w.several h u
  obtain ⟨d,a,e⟩ := h.fill w.room hv ht ne (w.lower_price h u l lo) (w.upper_price h l hi hv ht)
  rw [←e]
  exact a.build ⟨_,(pair_mem hv).1⟩ stock tr critical

end Rig

end
end Erdos1189.Dense
