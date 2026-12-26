import Erdos1189.Holes

namespace Erdos1189.Shell.Hull
open Finset Low
open scoped Classical
noncomputable section

variable {x d m i j y p q N : ℕ} {S : Finset ℕ}


/-! The least possible height of a family using a prescribed label,
with size free. The first ingredient is the stronger power cutoff. -/

def Fits (x d : ℕ) := ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → p^j ∣ d → p^j * (p+1) ≤ x

def labels (x : ℕ) := (Icc 2 x).filter fun d => 12 ≤ x ∧ Fits x d

theorem mem_labels : d ∈ labels x ↔ 1 < d ∧ d ≤ x ∧ 12 ≤ x ∧ Fits x d := by
  rw [labels,mem_filter,mem_Icc,and_assoc]
  rfl

theorem power_cap (h : IsIrreducibleCoveringSet S) (v : ∀ i ∈ S, i ≤ x) :
    Fits x (period S) := by
  intro p hp j a y
  by_contra! e
  have pos := pow_pos hp.pos j
  have r : ¬ p^(j+1) ∣ period S := by
    intro g
    apply e.not_ge
    refine le_trans ?_ (power_bound h hp (Nat.succ_pos _) g v)
    rw [pow_succ,pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left p hp.two_le; have := hp.two_le; omega)
  have f : (S.filter (fun m => p^j ∣ m)).card ≤ (Ioo 0 p).card := by
    refine card_le_card_of_injOn (fun m => m / p^j) ?_ ?_
    · intro m l
      obtain ⟨i,u⟩ := mem_filter.mp l
      have t := (v m i).trans_lt e
      have c : m / p^j < p+1 := by
        rw [Nat.div_lt_iff_lt_mul pos, mul_comm]
        exact t
      have n : m / p^j ≠ p := by
        intro a
        have b := Nat.mul_div_cancel' u
        rw [a,←pow_succ] at b
        exact r ((dvd_of_eq b).trans (divides_period i))
      exact mem_Ioo.mpr ⟨Nat.div_pos (Nat.le_of_dvd
        (Nat.zero_lt_one.trans (h.1.1 m i)) u) pos,(lt_of_le_of_ne (Nat.le_of_lt_succ c) n)⟩
    · intro m hm n hn he
      have hh := congrArg (· * p ^ j) he
      simpa only [Nat.div_mul_cancel (mem_filter.mp hm).2,
        Nat.div_mul_cancel (mem_filter.mp hn).2] using hh
  rw [Nat.card_Ioo] at f
  have g := prime_multiplicity h hp a y
  have := hp.two_le
  omega

theorem necessary (h : IsIrreducibleCoveringSet S) (v : ∀ i ∈ S, i ≤ x) : S ⊆ labels x := by
  have s := power_cap h v
  obtain ⟨q,hq,l,g⟩ := three_or_more h
  have u := s q hq 1 (by decide) (by simpa using g)
  rw [pow_one] at u
  intro d a
  exact mem_labels.mpr ⟨h.1.1 _ a,v _ a,(Nat.mul_le_mul l (Nat.succ_le_succ l)).trans u,fun p hp j y b =>
    s p hp j y (b.trans (divides_period a))⟩

theorem fits_of_dvd (f : Fits x d) (t : i ∣ d) : Fits x i :=
  fun p hp j a b => f p hp j a (b.trans t)

theorem fits_small (e : d * (d+1) ≤ x) (t : 0 < d) : Fits x d := by
  intro p _ j a b
  have u := Nat.le_of_dvd t b
  exact le_trans (Nat.mul_le_mul u
    (Nat.succ_le_succ ((Nat.le_self_pow a.ne' p).trans u))) e

end
end Erdos1189.Shell.Hull
