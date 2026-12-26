import Erdos1189.Catalogue
import Erdos1189.Rational

/-! All statistics from a single output list. The code need only
be decoded once. In particular all comparisons of masses are rational. -/
namespace Erdos1189.Catalogue
open Grid Finset Transport

def peak (A : Mask) : ℕ := if h : A.Nonempty then A.max' h else 0

def heights (k : ℕ) := (exactList k).image peak
def mass (k : ℕ) := bestMass (exactList k)

theorem heights_eq (k : ℕ) : (heights k : Set ℕ) = largestModulus k := by
  ext n
  constructor
  · intro hn
    obtain ⟨A,m,rfl⟩ := mem_image.mp (show n ∈ heights k from hn)
    obtain ⟨w,c⟩ := mem_exact.mp m
    exact ⟨A,w,c,by rw [peak,dite_eq_left w.1.nonempty]; exact isGreatest_max' A w.1.nonempty⟩
  · rintro ⟨A,w,c,h⟩
    exact mem_image.mpr ⟨A,mem_exact.mpr ⟨w,c⟩,
      by rw [peak,dite_eq_left w.1.nonempty]; exact (isGreatest_max' A w.1.nonempty).unique h⟩

theorem mass_exact (k : ℕ) : (mass k : ℝ) = maxReciprocalSum k := by
  change _ = sSup (values k)
  unfold mass bestMass
  split
  · rename_i e
    let T := (exactList k).image rationalMass
    have a : T.Nonempty := image_nonempty.mpr e
    suffices IsGreatest (values k) ((T.max' a : ℚ) : ℝ) from this.csSup_eq.symm
    constructor
    · obtain ⟨A,m,s⟩ := mem_image.mp (show T.max' a ∈ (exactList k).image rationalMass
        from max'_mem T a)
      obtain ⟨i,c⟩ := mem_exact.mp m
      exact ⟨A,i,c,by rw [←s,cast_mass]⟩
    · rintro _ ⟨A,i,c,rfl⟩
      have g : rationalMass A ≤ T.max' a :=
        le_max' _ _ (mem_image_of_mem _ (mem_exact.mpr ⟨i,c⟩))
      rw [←cast_mass]
      exact_mod_cast g
  · rename_i e
    have z : values k = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨A,i,c,_⟩
      exact e ⟨A,mem_exact.mpr ⟨i,c⟩⟩
    rw [z,Real.sSup_empty,Rat.cast_zero]

theorem mass_agrees (k : ℕ) : mass k = byMass k := by
  have g : (mass k : ℝ) = (byMass k : ℝ) := (mass_exact k).trans (byMass_exact k).symm
  exact_mod_cast g

end Erdos1189.Catalogue
