import Erdos1189.DaExponent

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

def units (n b u p : ℕ) := n^u / (b*p) * (b-1)
def cap (n D b : ℕ) (v : Scope) (p : ℕ) :=
  units n b (splitExp D v (idx n p)) p
def allow (n D p : ℕ) := n^(300*D) / p

variable {n D b i p : ℕ} {V : Pattern} {F : ℕ → Scope} {v S : Scope}

theorem units_bound (n b u p : ℕ) : b * (units n b u p * p) ≤ (b-1)*n^u := by
  calc
    _ = (b-1)*((b*p)*(n^u/(b*p))) := by unfold units; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)

theorem units_lt {u : ℕ} (hn : 0 < n) (hb : 0 < b) : units n b u p * p < n^u := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
  exact (units_bound ..).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hn _))

namespace Layer
variable (h : Layer n D V F)
include h

theorem index_eq (hp : p ∈ F i) : idx n p = i :=
  band_index h.scale (h.sub i hp)

theorem pos : 0 < n := by have := h.scale; omega

theorem cap_eq (b : ℕ) (v : Scope) (hp : p ∈ F i) :
    cap n D b v p = units n b (splitExp D v i) p := by
  rw [cap,h.index_eq hp]

theorem cap_pos (hb : 2 ≤ b) (bn : b ≤ n) (hv : v ∈ V) (hi : i ∈ v) (hp : p ∈ F i) :
    0 < cap n D b v p := by
  obtain ⟨⟨_,e⟩,pr⟩ := h.part hp
  have ha := (h.good.split_bounds hv hi).1
  have le : b*p ≤ n^(splitExp D v i) := calc
    _ ≤ n*n^(i+1) := Nat.mul_le_mul bn e
    _ = n^(i+2) := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right h.pos ha
  rw [h.cap_eq b v hp]
  exact Nat.mul_pos (Nat.div_pos le (Nat.mul_pos (by omega) pr.pos)) (by omega)

theorem cap_small (hb : 2 ≤ b) (hv : v ∈ V) (hi : i ∈ v) (hp : p ∈ F i) :
    cap n D b v p < p := by
  have lp := (h.part hp).1.1
  have e := (h.good.split_bounds hv hi).2.1
  rw [h.cap_eq b v hp]
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
  refine (units_lt h.pos (by omega : 0 < b)).trans_le ?_
  calc
    _ ≤ n^(i+i) := Nat.pow_le_pow_right h.pos (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul lp.le lp.le

theorem cap_trim (hb : 2 ≤ b) (bn : b ≤ n) (hv : v ∈ V) (hi : i ∈ v)
    (li : 200*D < i) (hp : p ∈ F i) : cap n D b v p < allow n D p := by
  have le := (h.good.split_bounds hv hi).2.2 li
  have pp := (h.part hp).2.pos
  have qpos := h.cap_pos hb bn hv hi hp
  rw [h.cap_eq b v hp,units] at qpos ⊢
  let t := n^(splitExp D v i) / (b*p)
  have ht : 0 < t := Nat.pos_of_mul_pos_right qpos
  calc
    _ < t*b := Nat.mul_lt_mul_of_pos_left (by omega) ht
    _ ≤ allow n D p := by
      unfold allow
      rw [Nat.le_div_iff_mul_le pp,mul_assoc]
      exact (Nat.div_mul_le_self ..).trans (Nat.pow_le_pow_right h.pos le)

theorem allow_le (hi : i ∈ V.biUnion id) (li : 200*D < i) (hp : p ∈ F i) :
    allow n D p ≤ n^(100*D-100) := by
  have := h.good.range hi
  have := h.good.large
  apply Nat.div_le_of_le_mul
  calc
    _ ≤ n^(i+(100*D-100)) := Nat.pow_le_pow_right h.pos (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ (h.part hp).1.1.le

theorem leaf_bounds (hi : i ∈ V.biUnion id) (hp : p ∈ F i) :
    n^100 < p ∧ p ≤ n^(300*D-100) ∧ (i ≤ 200*D → p ≤ n^(200*D-100)) ∧
        (200*D < i → n^(200*D+100) < p) := by
  have := h.good.range hi
  obtain ⟨l,u⟩ := (h.part hp).1
  exact ⟨lt_of_le_of_lt (Nat.pow_le_pow_right h.pos (by omega)) l,
    u.trans (Nat.pow_le_pow_right h.pos (by omega)),
    fun _ => u.trans (Nat.pow_le_pow_right h.pos (by omega)),
    fun _ => lt_of_le_of_lt (Nat.pow_le_pow_right h.pos (by omega)) l⟩

end Layer

end
end Erdos1189.Dense
