import Erdos1189.OrbitSpectrum
import Erdos1189.SelectiveBest
import Erdos1189.Rational
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Optimize the reciprocal sum using the very same program. Keep
one rational basis of high-value suffixes; do not form the catalogue. -/

open Transport

def focus (u : List ℕ) (k : ℕ) (M : Readout) :=
  times M (grade u (fun j => if j = k then 1 else 0))

def records (k x : ℕ) (M : Readout) :=
  let u := sites k x
  Selective.winners u (focus u k M) (fun d => (d : ℚ)⁻¹)

def priceAt (k x : ℕ) := bestMass (records k x (program (sites k x)))
def maximumSum (k : ℕ) := priceAt k (3 * 2^(k-3))

theorem focused (d : u.Nodup) (v : legal u) (s : S ⊆ u.toFinset) (k : ℕ) :
    Register.score (focus u k (program u)) u (bits S) ≠ 0 ↔
      IsIrreducibleCoveringSet S ∧ S.card = k := by
  rw [focus,times_score,grade_score d s,reads d v s]
  by_cases a : IsIrreducibleCoveringSet S <;> by_cases b : S.card = k <;> simp [a,b]

theorem record_limit (k x : ℕ) (M : Readout) :
    (records k x M).card ≤ width M * ((sites k x).length+1) := by
  apply (Selective.limit ..).trans
  rw [focus,(widths _ _).2,grade,count_width]

theorem valid (m : S ∈ records k x (program (sites k x))) :
    IsIrreducibleCoveringSet S ∧ S.card = k ∧ ∀ i ∈ S, i ≤ x := by
  obtain ⟨d,v,_⟩ := site_ok k x
  obtain ⟨s,t⟩ := Selective.eligible m
  obtain ⟨i,c⟩ := (focused d v s k).mp t
  rw [sites,sort_toFinset] at s
  exact ⟨i,c,fun _ b => (mem_Icc.mp (mem_filter.mp (Profile.contained _ _ (s b))).1).2⟩

theorem dominates (i : IsIrreducibleCoveringSet S) (e : S.card = k)
    (b : ∀ j ∈ S, j ≤ x) :
    ∃ T ∈ records k x (program (sites k x)), rationalMass S ≤ rationalMass T := by
  obtain ⟨d,v,c⟩ := site_ok k x
  have s := (Profile.kept i e.le b).trans c
  exact Selective.enough d s (fun j => (j : ℚ)⁻¹) ((focused d v s _).mpr ⟨i,e⟩)

theorem local_maximum (k x : ℕ) : (priceAt k x : ℝ) = sSup (under x k) := by
  let L := records k x (program (sites k x))
  change (bestMass L : ℝ) = _
  unfold bestMass
  split
  next e =>
    let T := L.image rationalMass
    have a : T.Nonempty := image_nonempty.mpr e
    suffices IsGreatest (under x k) ((T.max' a : ℚ) : ℝ) from this.csSup_eq.symm
    constructor
    · obtain ⟨A,m,s⟩ := mem_image.mp (show T.max' a ∈ L.image rationalMass from max'_mem T a)
      obtain ⟨i,c,u⟩ := valid m
      exact ⟨A,i,c,u,by rw [←s,cast_mass]⟩
    rintro _ ⟨A,i,c,u,rfl⟩
    obtain ⟨B,m,h⟩ := dominates i c u
    rw [←cast_mass]
    have g : rationalMass A ≤ T.max' a := h.trans (le_max' _ _ (mem_image_of_mem _ m))
    exact_mod_cast g
  next e =>
    have z : under x k = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨A,i,c,u,_⟩
      obtain ⟨B,m,_⟩ := dominates i c u
      exact e ⟨B,m⟩
    rw [z,Real.sSup_empty,Rat.cast_zero]

theorem maximum_exact (k : ℕ) : (maximumSum k : ℝ) = maxReciprocalSum k := by
  rw [maximumSum,local_maximum]
  change sSup _ = sSup (values k)
  congr 1
  ext s
  constructor
  · rintro ⟨A,h,c,_,v⟩
    exact ⟨A,h,c,v⟩
  rintro ⟨A,h,c,v⟩
  have t := isGreatest_max' A h.1.nonempty
  have l := (sharp_maximum k (by rw [←c]; exact at_least_five h)).2
    (show A.max' _ ∈ largestModulus k from ⟨A,h,c,t⟩)
  exact ⟨A,h,c,fun _ m => (t.2 m).trans l,v⟩

end
end Erdos1189.Orbit
