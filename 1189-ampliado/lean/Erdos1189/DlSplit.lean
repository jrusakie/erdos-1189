import Erdos1189.DlCycles
import Erdos1189.DlSquare

/-! Recover the exact upper support from an integer. A prime above
the cutoff can occur at most once and goes to just one layer. -/
namespace Erdos1189.Dense.Dl
open Finset
open scoped Classical
noncomputable section

def topPart (n : ℕ) (M : Scope) (t : ℕ) :=
  t.primeFactors.filter fun p => n < p ∨ p ∈ M

variable {K n l t : ℕ} {M : Scope} {f : ℕ → Scope}

theorem top_dvd (n : ℕ) (M : Scope) (t : ℕ) : volume (topPart n M t) ∣ t :=
  (Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)

theorem top_reads (n : ℕ) (r : Reads l f t.primeFactors) :
    Reads l f (topPart n (markers l f) t) := by
  intro i hi
  refine (r i hi).trans (card_le_card ?_)
  intro p hp
  obtain ⟨d,hf⟩ := mem_inter.mp hp
  exact mem_inter.mpr ⟨mem_filter.mpr
    ⟨d,Or.inr (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hf⟩)⟩,hf⟩

theorem top_upper (n : ℕ) (hl : 1 ≤ l) (r : Reads l f t.primeFactors) :
    Upper n (markers l f) (topPart n (markers l f) t) := by
  constructor
  · have h := top_reads n r 0 hl
    have le := h.trans (card_le_card inter_subset_left)
    exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) le)
  intro p hp
  obtain ⟨inT,hp⟩ := mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors inT,hp⟩

theorem split_low (hk : K ≤ n) (hm : Clear K M) (ht : 0 < t)
    (a : Short K n t) (b : Thin K t) : t / volume (topPart n M t) ∣ lowN n M := by
  let V := volume (topPart n M t)
  have he : t / V * V = t := Nat.div_mul_cancel (top_dvd n M t)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  rintro p (_|j) hp hd
  · simp
  have d : p^(j+1) ∣ t := (hd.trans (dvd_mul_right _ V)).trans (dvd_of_eq he)
  have ep : j+1 ≤ t.factorization p := (hp.pow_dvd_iff_le_factorization ht.ne').mp d
  have dz : p ∣ t / V := (dvd_pow_self p (Nat.succ_ne_zero j)).trans hd
  have outside : ¬ (n < p ∨ p ∈ M) := by
    intro top
    have big : K < p := top.elim (fun h => hk.trans_lt h) (fun h => (hm p h).2)
    have mem : p ∈ topPart n M t := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (Nat.succ_ne_zero j)).trans d,ht.ne'⟩,top⟩
    have sq : p^2 ∣ t := by
      rw [pow_two]
      exact (Nat.mul_dvd_mul dz (dvd_prod_of_mem id mem)).trans (dvd_of_eq he)
    exact (show ¬ 2 ≤ 1 by decide) (((hp.pow_dvd_iff_le_factorization ht.ne').mp sq).trans
      (b p hp big))
  have small : p ≤ n := le_of_not_gt fun h => outside (Or.inl h)
  refine (pow_dvd_lowN_iff hp (Nat.succ_pos j)).mpr ⟨?_,fun h => outside (Or.inr h)⟩
  rcases le_or_gt p K with lo|hi
  · exact (Nat.pow_le_pow_right hp.pos ep).trans (a p hp lo)
  exact (Nat.pow_le_pow_right hp.pos (ep.trans (b p hp hi))).trans (by simpa using small)

theorem good_split (hk : K ≤ n) (hl : 1 ≤ l) (hm : Clear K (markers l f))
    (ht : 0 < t) (a : Short K n t) (b : Thin K t) (r : Reads l f t.primeFactors) :
    dlGood n l f t :=
  ⟨_,_,split_low hk hm ht a b,top_upper n hl r,top_reads n r,
    (Nat.div_mul_cancel (top_dvd _ _ t)).symm⟩

end
end Erdos1189.Dense.Dl
