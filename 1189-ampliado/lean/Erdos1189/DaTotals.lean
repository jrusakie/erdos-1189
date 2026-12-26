import Erdos1189.DaFlexible

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

def bulk (r : Rig) := ∑ v ∈ r.paired, r.value r.z.star v
def basePrice (r : Rig) := 6*r.step^2 + ∑ v ∈ r.paired, r.step * r.rightMax v

def width (r : Rig) : Prop :=
  ∀ v ∈ r.paired, ∀ i ∈ v, 3*r.step+1 ≤ r.z.axis r.z.star v i

theorem Ready.right (h : r.Ready) (hv : v ∈ r.paired) :
    r.rightMax v ≤ 2*r.z.n^(300*r.z.D) := by
  obtain ⟨gv,hc,lg⟩ := pair_mem hv
  let i := tailBand v
  have iv : i ∈ v := (ends hv).2.1
  have bi := in_bands gv iv
  let s := r.z.n^(300*r.z.D)
  have e (p : ℕ) (hp : p ∈ r.z.F i) :
      (r.z.star v p:ℝ) ≤ s*(p:ℝ)⁻¹ := by
    have le : r.z.star v p ≤ s/p :=
      (h.field.cap_trim h.valid.bpos h.valid.bsmall gv iv (lg i iv) hp).le
    have pos := (h.field.part hp).2.pos
    have pr : (0:ℝ) < p := by exact_mod_cast pos
    rw [←div_eq_mul_inv, le_div_iff₀ pr]
    exact_mod_cast (Nat.le_div_iff_mul_le pos).mp le
  have j := sum_le_sum e
  rw [←mul_sum] at j
  have z := j.trans (mul_le_mul_of_nonneg_left (h.avg i bi) (Nat.cast_nonneg s))
  rw [←Nat.cast_sum,mul_comm (s:ℝ)] at z
  exact (Nat.sub_le ..).trans (show (∑ p ∈ r.z.F i, r.z.star v p) ≤ 2*s by exact_mod_cast z)

theorem Ready.ranges (h : r.Ready) (w : r.width) (hv : v ∈ r.paired) :
    3*r.step ≤ r.leftMax v ∧ 3*r.step ≤ r.rightMax v ∧ r.rightMax v < r.step^2 := by
  obtain ⟨e,j,_⟩ := ends hv
  have l := w _ hv _ e
  have u := w _ hv _ j
  refine ⟨by unfold leftMax; omega,by unfold rightMax; omega,?_⟩
  apply lt_of_le_of_lt (h.right hv)
  have g := h.ge
  have n := h.field.scale
  refine (Nat.mul_le_mul_right _ n).trans_lt ?_
  rw [←pow_succ',step,←pow_mul]
  exact pow_lt_pow_right₀ (by omega) (by omega)

theorem Ready.price_bound (h : r.Ready) :
    r.basePrice ≤ (6 + r.z.V.card*2) * r.z.n^(600*r.z.D-1) := by
  have g := h.ge
  have a : r.step^2 ≤ r.z.n^(600*r.z.D-1) := by
    rw [step,←pow_mul]
    exact Nat.pow_le_pow_right h.field.pos (by omega)
  have b (v) (hv : v ∈ r.paired) : r.step * r.rightMax v ≤ 2*r.z.n^(600*r.z.D-1) := by
    refine (Nat.mul_le_mul_left _ (h.right hv)).trans ?_
    rw [step,mul_left_comm,←pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.field.pos (by omega))
  rw [basePrice,add_mul,mul_assoc]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ a) ((sum_le_sum b).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ (card_le_card (filter_subset ..))

theorem Ready.bulk_price (h : r.Ready) (w : r.width) :
    r.bulk ≤ 4 * r.weightSum r.z.star ∧
    ∀ v ∈ r.paired, r.leftMax v * r.rightMax v ≤ r.value r.z.star v := by
  have e (v) (hv : v ∈ r.paired) :
      r.value r.z.star v = (r.leftMax v + 1) * (r.rightMax v + 1) := by
    obtain ⟨a,b,_⟩ := ends hv
    have x := w _ hv _ a
    have y := w _ hv _ b
    rw [value,endpoints hv,leftMax,rightMax,Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel (by omega)]
  constructor
  · rw [max_sum,mul_sum]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨a,b,_⟩ := h.ranges w hv
    have p := h.step_pos
    rw [e v hv,show 4*(r.leftMax v*r.rightMax v) =
      2*r.leftMax v*(2*r.rightMax v) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  · intro v hv
    rw [e v hv]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)

theorem Ready.fill (h : r.Ready) (w : r.width)
    {k low : ℕ} (u : v ∈ r.paired) (t : S ∈ r.paired) (ne : v ≠ S)
    (lo : r.cost low r.z.star + r.basePrice ≤ k + r.weightSum r.z.star)
    (hi : k + r.value r.z.star v + r.value r.z.star S ≤ r.cost low r.z.star) :
    ∃ d : Choice, r.Active d ∧ r.cost low d = k := by
  let a := k + r.weightSum r.z.star - r.cost low r.z.star
  have le : r.basePrice ≤ a := by unfold a; omega
  have hr := (h.bulk_price w).2 _ u
  have hs := (h.bulk_price w).2 _ t
  have up : a + r.leftMax v*r.rightMax v + r.leftMax S*r.rightMax S ≤
      ∑ i ∈ r.paired, r.leftMax i * r.rightMax i := by
    rw [←max_sum]
    unfold a
    omega
  obtain ⟨x,y,b,eq⟩ := fill_products h.step_pos (fun _ hv => h.ranges w hv) u t ne le up
  obtain ⟨d,hd,off,e⟩ := h.vary b
  have ex := hd.exchange off low
  rw [e,eq] at ex
  exact ⟨d,hd,by unfold a at ex; omega⟩

end Rig

end
end Erdos1189.Dense
