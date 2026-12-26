import Erdos1189.JfBound

/-! Scaling a stable family preserves all old prime-power
multiplicities. At new primes we ask for enough users in total. -/
namespace Erdos1189.Sieved.Exterior
open Finset Filter Grid Shell Fixed
open scoped Classical
noncomputable section

variable {k d p x y z : ℕ} {D : Mask}

def stretch (z : ℕ) (D : Mask) := D.image (z*·)

theorem stretch_card (zp : 0 < z) (D : Mask) : (stretch z D).card = D.card :=
  card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left zp e)

theorem stretch_price (zp : 0 < z) (b : z*(z+1) ≤ y) (l : z*x ≤ y)
    (hd : d ∈ Hull.stockAt x) : z*d ∈ Hull.stockAt y := by
  obtain ⟨i,pr⟩ := mem_filter.mp hd
  obtain ⟨dp,dx⟩ := mem_Icc.mp i
  have pos : 0 < d := by omega
  have q : 2 ≤ z*d := dp.trans (Nat.le_mul_of_pos_left _ zp)
  have w : z*d ≤ y := (Nat.mul_le_mul_left _ dx).trans l
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨q,w⟩,?_⟩
  rw [Hull.price,max_le_iff,max_le_iff,Finset.sup_le_iff] at pr ⊢
  refine ⟨⟨pr.1.1.trans ((Nat.le_mul_of_pos_left _ zp).trans l),w⟩,?_⟩
  intro p hp
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
  have zle := Nat.le_of_dvd zp (Nat.ordProj_dvd z p)
  rw [Nat.factorization_mul zp.ne' pos.ne',Finsupp.add_apply,pow_add,mul_assoc]
  by_cases a : p ∣ d
  · exact (Nat.mul_le_mul zle (pr.2 p (Nat.mem_primeFactors.mpr ⟨pp,a,pos.ne'⟩))).trans l
  have small := Nat.le_of_dvd zp ((pp.dvd_mul.mp pd).resolve_right a)
  rw [Nat.factorization_eq_zero_of_not_dvd a,pow_zero,one_mul]
  exact (Nat.mul_le_mul zle (Nat.succ_le_succ small)).trans b

theorem stretch_stable (valid : ∀ i ∈ D, 1 < i) (h : Stable D)
    (zp : 0 < z) (sz : z ≤ D.card) : Stable (stretch z D) := by
  refine Subset.antisymm ?_ (Profile.fewer _)
  intro x hx
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  refine mem_filter.mpr ⟨hx,fun p hp => ?_⟩
  have dp : 0 < d := by have := valid d hd; omega
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_mul zp.ne' dp.ne',Finsupp.add_apply,pow_add]
  have zd : p^z.factorization p ∣ z := Nat.ordProj_dvd z p
  by_cases a : p ∣ d
  · have u : d ∈ Profile.peel D := (le_of_eq (show D = Profile.peel D from h)) hd
    have old := (mem_filter.mp u).2 p (Nat.mem_primeFactors.mpr ⟨pp,a,dp.ne'⟩)
    refine old.trans ?_
    rw [←stretch_card zp (D.filter _)]
    apply card_le_card
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨m,e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_image_of_mem _ m,Nat.mul_dvd_mul zd e⟩
  have l := Nat.le_of_dvd zp ((pp.dvd_mul.mp pd).resolve_right a)
  rw [Nat.factorization_eq_zero_of_not_dvd a,pow_zero,mul_one]
  refine (l.trans sz).trans ?_
  rw [←stretch_card zp D]
  apply card_le_card
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨hy,dvd_mul_of_dvd_left zd j⟩

end
end Erdos1189.Sieved.Exterior
