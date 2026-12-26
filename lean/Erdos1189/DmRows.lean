import Erdos1189.DmSmooth

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! Each hit specifies at least one prime in its band. Different bands
have disjoint alphabets, even when the row has repeated prime factors. -/

def Hit (n a i : ℕ) := ∃ p ∈ band n i, p ∣ a
def Hits (n a : ℕ) (v : BandSet) := ∀ i ∈ v, Hit n a i
def rows (n x : ℕ) (v : BandSet) := (Icc 1 x).filter (fun a => Hits n a v)
def fee (n i : ℕ) := ∑ p ∈ band n i, (p:ℝ)⁻¹
def price (n : ℕ) (v : BandSet) := ∏ i ∈ v, fee n i

theorem mem_rows : a ∈ rows n x v ↔ a ∈ Icc 1 x ∧ Hits n a v := mem_filter

theorem fee_nn (n i : ℕ) : 0 ≤ fee n i :=
  sum_nonneg fun _ _ => by positivity

theorem price_nn (n : ℕ) (v : BandSet) : 0 ≤ price n v :=
  prod_nonneg fun _ _ => fee_nn _ _

theorem band_mem : p ∈ band n i ↔ (n^i < p ∧ p ≤ n^(i+1)) ∧ p.Prime := by
  rw [band,mem_filter,mem_Ioc]

theorem band_unique (t : 0 < n) (h : p ∈ band n i) (e : p ∈ band n j) : i = j := by
  obtain ⟨⟨a,b⟩,_⟩ := band_mem.mp h
  obtain ⟨⟨c,d⟩,_⟩ := band_mem.mp e
  rcases lt_trichotomy i j with u|u|u
  · exact (c.not_ge (b.trans (pow_le_pow_right₀ t u))).elim
  · exact u
  · exact (a.not_ge (d.trans (pow_le_pow_right₀ t u))).elim

theorem hit_peel (t : 0 < n) (h : p ∈ band n i) (e : i ∉ v)
    (g : Hits n (p*a) v) : Hits n a v := by
  intro j u
  obtain ⟨q,m,w⟩ := g j u
  have y : q ≠ p := fun l => e ((band_unique t h (l ▸ m)).symm ▸ u)
  have f := (band_mem.mp m).2
  exact ⟨q,m,(f.dvd_mul.mp w).resolve_left (fun b =>
    y ((Nat.prime_dvd_prime_iff_eq f (band_mem.mp h).2).mp b))⟩

theorem hit_floor (t : 0 < n) (g : Hits n a v) (u : 0 < a) :
    n^(∑ i ∈ v, i) ≤ a := by
  induction v using Finset.induction_on generalizing a with
  | empty => simpa
  | @insert i v e ih =>
    obtain ⟨p,h,b,rfl⟩ := g i (mem_insert_self _ _)
    have f : Hits n (p*b) v := fun j m => g j (mem_insert_of_mem m)
    rw [sum_insert e,pow_add]
    exact Nat.mul_le_mul (band_mem.mp h).1.1.le
      (ih (hit_peel t h e f) (Nat.pos_of_mul_pos_left u))

theorem rows_sub (t : 0 < n) (e : i ∉ v) (x : ℕ) :
    rows n x (insert i v) ⊆ (band n i).biUnion
      (fun p => (rows n (x/p) v).image (fun b => p*b)) := by
  intro a u
  obtain ⟨l,g⟩ := mem_rows.mp u
  obtain ⟨p,h,b,rfl⟩ := g i (mem_insert_self _ _)
  have f : Hits n (p*b) v := fun j m => g j (mem_insert_of_mem m)
  obtain ⟨y,z⟩ := mem_Icc.mp l
  have q := (band_mem.mp h).2.pos
  exact mem_biUnion.mpr ⟨p,h,mem_image.mpr ⟨b,mem_rows.mpr ⟨mem_Icc.mpr
    ⟨Nat.pos_of_mul_pos_left y,(Nat.le_div_iff_mul_le q).mpr (by rwa [Nat.mul_comm])⟩,
      hit_peel t h e f⟩,rfl⟩⟩

theorem rows_le (t : 0 < n) (v : BandSet) (x : ℕ) :
    ((rows n x v).card:ℝ) ≤ x * price n v := by
  induction v using Finset.induction_on generalizing x with
  | empty => simp [rows,Hits,price]
  | @insert i v e ih =>
    have g : (rows n x (insert i v)).card ≤ ∑ p ∈ band n i, (rows n (x/p) v).card :=
      (card_le_card (rows_sub t e x)).trans
        (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
    refine (Nat.cast_le.mpr g).trans ?_
    rw [Nat.cast_sum,price,prod_insert e,fee,sum_mul,mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [←mul_assoc,←div_eq_mul_inv]
    exact (ih _).trans (mul_le_mul_of_nonneg_right Nat.cast_div_le (price_nn _ _))

end
end Erdos1189.Dense.GridMass
