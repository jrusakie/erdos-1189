import Erdos1189.Scales

/-! What is counted: in each split, the common exterior table,
both families of local tables, then all pairs of projected supports
before the disjointness test. In each orientation, the transfer table.
A table size here counts its final layer. Earlier layers are subsets. -/
namespace Erdos1189.Grid
open Finset
noncomputable section

def splitSize (W U : Mask) (K : ℕ) (j : Cut) :=
  (outsideStates W U K j).card + (traces W U K j true).card +
  (traces W U K j false).card + (pairs W U K j).card

def orientedSize (W U : Mask) (k : ℕ) (D : Finset Cut) :=
  let J := cuts (width k)
  (table W U full (charge J D) k (J.card*(threshold k-1))).card

def work (W U : Mask) (k : ℕ) :=
  let J := cuts (width k)
  (∑ D ∈ J.powerset, orientedSize W U k D) +
  ∑ j ∈ J, splitSize W U (k-threshold k) j

def layerSize (k x : ℕ) := work (range (period (pool x))) (pool x) k

theorem splitSize_le {U : Mask} {x : ℕ} (W : Mask) (K : ℕ) (j : Cut)
    (pos : 0 < x) (le : ∀ d ∈ U, d ≤ x) :
    splitSize W U K j ≤ 4 * (16^U.card*x^K) := by
  have b1 := (exterior_bound W K j pos le).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 4 ≤ 16) U.card))
  have b2 (v) := (trace_bound W K j v pos le).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 8 ≤ 16) U.card))
  unfold splitSize
  have ht := b2 true
  have hf := b2 false
  have hp := pairs_bound W K j pos le
  omega

theorem earlier_smaller {U V W : Mask} {c : Price} {O : Options} {k e : ℕ}
    (sub : V ⊆ U) : table W V O c k e ⊆ table W U O c k e := by
  intro s h
  obtain ⟨le,t,r⟩ := mem_table.mp h
  exact mem_table.mpr ⟨le,t.trans sub,r⟩

theorem accounts {U : Mask} {k x y A : ℕ}
    (W : Mask) (sub : U ⊆ Icc 1 x)
    (hk : 3 ≤ k) (kx : k ≤ x)
    (hy : 2 ≤ y) (hl : 1 ≤ Real.log (y : ℝ))
    (a : 0 < A) (cx : 16*x ≤ A*k) (hr : y * y^A ≤ width k) :
    work W U k * y^(k/16) ≤
      (2^(cuts (width k)).card + 4*(cuts (width k)).card) * (16^U.card * x^k) := by
  let J := cuts (width k)
  have yw : y ≤ width k := (Nat.le_mul_of_pos_right _ (by positivity : 0 < y^A)).trans hr
  have rw' : y^A ≤ width k := (Nat.le_mul_of_pos_left _ (by omega : 0 < y)).trans hr
  have big : 2 < width k :=
    (show 2 < y*y^A from (by decide : 2 < 2*2).trans_le
      (Nat.mul_le_mul hy (hy.trans (Nat.le_self_pow a.ne' _)))).trans_le hr
  have hx := factorial_fits big kx hk rw'
  have xy : y ≤ x :=
    (Nat.le_self_pow a.ne' y).trans ((Nat.self_le_factorial _).trans
      ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans hx))
  have o (D) : orientedSize W U k D * y^(k/16) ≤ 16^U.card * x^k :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < y)
      (by omega : k/16 ≤ k/2))).trans ((concentrated_bound W D sub hy hl xy a cx hr hx).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 4 ≤ 16) _)))
  have d (j) : splitSize W U (k-threshold k) j * y^(k/16) ≤ 4 * (16^U.card*x^k) := by
    refine (Nat.mul_le_mul (splitSize_le W _ j (by omega : 0 < x)
      (fun m h => (mem_Icc.mp (sub h)).2)) (cut_saving big kx hk (by omega) yw)).trans ?_
    rw [mul_assoc,mul_assoc,← pow_add,Nat.sub_add_cancel (limit_threshold (by omega : 0 < k))]
  unfold work
  dsimp only
  rw [add_mul,sum_mul,sum_mul,add_mul]
  apply Nat.add_le_add
  · have := sum_le_sum (s:=J.powerset) (fun D _ => o D)
    rwa [sum_const,smul_eq_mul,card_powerset] at this
  · have := sum_le_sum (s:=J) (fun j _ => d j)
    rwa [sum_const,smul_eq_mul,← mul_assoc, mul_comm J.card 4] at this

end
end Erdos1189.Grid
