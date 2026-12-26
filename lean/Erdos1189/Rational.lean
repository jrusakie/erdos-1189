import Erdos1189.Frontier
import Erdos1189.Joint

/-! Exact rational maximization of the reciprocal sum by matching.
No factorial denominator is used. It is a different optimization from
minimizing the largest label. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D G : Mask} {k x n j t : ℕ} {P F : Collection}

theorem Earlier.reciprocal (e : Earlier A B) (v : ∀ a ∈ A, 1 < a) :
    reciprocals B ≤ reciprocals A := by
  obtain ⟨f,i,m,l⟩ := e.pairing
  have good (q : ℕ) (h : q ∈ B) : 0 < (f q : ℝ) := by
    have mem : f q ∈ A := m ▸ mem_image_of_mem f h
    exact_mod_cast Nat.zero_lt_one.trans (v _ mem)
  unfold reciprocals
  rw [←m,sum_image i]
  refine sum_le_sum ?_
  intro q h
  simpa only [one_div] using one_div_le_one_div_of_le
    (good q h) (show (f q:ℝ) ≤ q by exact_mod_cast l q h)

def rationalMass (A : Mask) : ℚ := ∑ d ∈ A, (d : ℚ)⁻¹

theorem cast_mass (A : Mask) : (rationalMass A : ℝ) = reciprocals A := by
  simp only [rationalMass,reciprocals,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

def bestMass (S : Collection) : ℚ :=
  if e : S.Nonempty then (S.image rationalMass).max' (image_nonempty.mpr e) else 0

def massAt (k x j : ℕ) := bestMass (selected (generators k x).1 x j)

def byMass (k : ℕ) := massAt k (3 * 2^(k-3)) k

def under (x j : ℕ) := {v : ℝ | ∃ A, IsIrreducibleCoveringSet A ∧ A.card = j ∧
  (∀ a ∈ A, a ≤ x) ∧ v = reciprocals A}

theorem best_iff (r : Represents k x F) (cap : j ≤ k) :
    (bestMass (selected F x j) : ℝ) = sSup (under x j) := by
  let S := selected F x j
  change (bestMass S : ℝ) = _
  unfold bestMass
  split
  · rename_i e
    let T := S.image rationalMass
    have a : T.Nonempty := image_nonempty.mpr e
    suffices IsGreatest (under x j) ((T.max' a : ℚ) : ℝ) from this.csSup_eq.symm
    constructor
    · obtain ⟨A,m,s⟩ := mem_image.mp (show T.max' a ∈ S.image rationalMass from max'_mem T a)
      obtain ⟨i,c,u⟩ := selected_ok r m
      exact ⟨A,i,c,u,by rw [←s,cast_mass]⟩
    · rintro _ ⟨A,i,c,u,rfl⟩
      obtain ⟨B,m,h⟩ := selected_complete r cap i c u
      apply (h.reciprocal (selected_ok r m).1.1.1).trans
      rw [←cast_mass]
      have g : rationalMass B ≤ T.max' a := le_max' _ _ (mem_image_of_mem _ m)
      exact_mod_cast g
  · rename_i e
    have z : under x j = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨A,i,c,u,_⟩
      obtain ⟨B,m,_⟩ := selected_complete r cap i c u
      exact e ⟨B,m⟩
    rw [z,Real.sSup_empty,Rat.cast_zero]

theorem massAt_exact (cap : j ≤ k) : (massAt k x j : ℝ) = sSup (under x j) :=
  best_iff (generator_rep k x) cap

theorem byMass_exact (k : ℕ) : (byMass k : ℝ) = maxReciprocalSum k := by
  unfold byMass
  rw [massAt_exact (le_refl _)]
  change sSup _ = sSup (values k)
  congr 1
  ext s
  constructor
  · rintro ⟨A,h,c,_,v⟩
    exact ⟨A,h,c,v⟩
  · rintro ⟨A,h,c,v⟩
    refine ⟨A,h,c,fun d m => ?_,v⟩
    have l := sharp_cutoff h ((by decide : 3 ≤ 5).trans (at_least_five h))
    rw [c] at l
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (period_ne h.1.1)) (divides_period m)).trans l

end Erdos1189.Transport
