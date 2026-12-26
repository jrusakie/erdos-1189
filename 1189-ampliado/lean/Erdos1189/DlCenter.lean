import Erdos1189.DlMissing
import Mathlib.Data.Nat.ChineseRemainder

/-! Filling all but the zero class in the lower period. -/
namespace Erdos1189.Dense.Dl
open Finset Low
open scoped Classical
noncomputable section

def Centered (n : ℕ) (M : Scope) (c : ℕ → ℕ) : Prop :=
  ∀ p j i, Row n M p j i →
    c (label M p j i) ≡ p^j * (i+1) [MOD p^(j+1)] ∧ tag M i ∣ c (label M p j i)

theorem centers (n : ℕ) (M : Scope) : ∃ c, Centered n M c := by
  have H (m : ℕ) : ∃ a : ℕ, ∀ p j i, Row n M p j i → label M p j i = m →
      a ≡ p^j * (i+1) [MOD p^(j+1)] ∧ tag M i ∣ a := by
    by_cases h : m ∈ base n M
    · obtain ⟨p,j,i,hr,rfl⟩ := mem_base.mp h
      obtain ⟨a,ha,hd⟩ := Nat.chineseRemainder
        ((tag_coprime (M:=M) hr.prime hr.index).pow_left (j+1)) (p^j*(i+1)) 0
      refine ⟨a,?_⟩
      intro q k r h' e
      obtain ⟨rfl,rfl,rfl⟩ := h'.unique hr e
      exact ⟨ha,Nat.modEq_zero_iff_dvd.mp hd⟩
    exact ⟨0,fun p j i hr e => (h (mem_base.mpr ⟨p,j,i,hr,e⟩)).elim⟩
  choose c hc using H
  exact ⟨c,fun p j i hr => hc _ p j i hr rfl⟩

variable {M : Scope} {n : ℕ} {c : ℕ → ℕ}

theorem Setup.missed_nat (s : Setup n M) (hc : Centered n M c) (z : ℕ)
    (miss : ∀ m ∈ base n M, ¬ z ≡ c m [MOD m]) : lowN n M ∣ z := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro e
    induction e with
    | zero => simp
    | succ j inner =>
      intro hp hd
      obtain ⟨cut,free⟩ := (pow_dvd_lowN_iff hp (Nat.succ_pos j)).mp hd
      have prev := inner hp ((pow_dvd_pow p (Nat.le_succ j)).trans hd)
      obtain ⟨w,hw⟩ := prev
      by_cases hw0 : w % p = 0
      · rw [hw,pow_succ]
        exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero hw0)
      let i := w % p - 1
      have ei : i+1 = w % p := Nat.sub_add_cancel (Nat.pos_of_ne_zero hw0)
      have hi : i+1 < p := ei.trans_lt (Nat.mod_lt w hp.pos)
      have r : Row n M p j i := ⟨hp,free,cut,hi⟩
      have div : tag M i ∣ z := by
        rw [Nat.dvd_iff_prime_pow_dvd_dvd]
        rintro q (_|k) hq dq
        · simp
        have small := tag_small hi hq ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans dq)
        exact ih q small _ hq (dq.trans (tag_dvd s.primes s.two s.big (hi.le.trans r.prime_le)))
      obtain ⟨h₁,h₂⟩ := hc _ _ _ r
      exfalso
      apply miss _ (mem_base.mpr ⟨p,j,i,r,rfl⟩)
      rw [show label M p j i = p^(j+1) * tag M i from rfl,
        ← Nat.modEq_and_modEq_iff_modEq_mul ((tag_coprime hp hi).pow_left _)]
      refine ⟨Nat.ModEq.trans ?_ h₁.symm,(Nat.modEq_zero_iff_dvd.mpr div).trans
        (Nat.modEq_zero_iff_dvd.mpr h₂).symm⟩
      rw [hw,pow_succ,ei]
      exact Nat.ModEq.mul_left' _ (show w ≡ w % p [MOD p] from (Nat.mod_mod _ _).symm)

theorem Setup.missed (s : Setup n M) (hc : Centered n M c) (z : ℤ)
    (miss : Miss (base n M) (fun m => ↑(c m)) z) : z ≡ 0 [ZMOD lowN n M] := by
  let w := (z % (lowN n M : ℤ)).toNat
  have he : (w : ℤ) ≡ z [ZMOD lowN n M] := by
    have nz : (lowN n M : ℤ) ≠ 0 := by exact_mod_cast lowN_ne n M
    unfold w
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nz)]
    exact Int.emod_emod _ _
  apply he.symm.trans
  rw [Int.modEq_zero_iff_dvd,Int.natCast_dvd_natCast]
  apply s.missed_nat hc
  intro m hm hit
  apply miss m hm
  exact (he.symm.of_dvd (by exact_mod_cast s.read hm)).trans (Int.natCast_modEq_iff.mpr hit)

end
end Erdos1189.Dense.Dl
