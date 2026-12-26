import Erdos1189.BuildBinomial
namespace Erdos1189.Synthesis
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape Erdos1189.Indicator Erdos1189.Krylov
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register
variable {X Y V R : Device} {P₀ Q₀ : Readout}

/-! The diagonal penalty and its individual Lagrange factors. -/

def polynomial (L : ℕ) (T : Mask) : Polynomial ℚ :=
  ∏ j ∈ T, (Polynomial.X - Polynomial.C ((j*L : ℕ) : ℚ))

def layer (U T : Mask) : Device :=
  moment (T.card+1) (polynomial (period U) T)
    (fun i a => ((a.2 * (period U / i) : ℕ) : ℚ))

def defect (U T : Mask) (e : Index) := ∏ j ∈ T, error U j e

def scale (U T : Mask) (j : ℕ) :=
  ∏ h ∈ T.erase j, (((j*period U : ℕ) : ℚ) - (h*period U : ℕ))

theorem layer_width (U T : Mask) : width (layer U T) = T.card+1 := moment_width ..

theorem layer_value (d : u.Nodup) (t : e.support ⊆ u.toFinset) (S T : Mask) :
    value (layer u.toFinset T) u S e = defect u.toFinset T e := by
  let L := period u.toFinset
  have b : (polynomial L T).natDegree < T.card+1 := by
    refine Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le T _).trans ?_)
    simp only [Polynomial.natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,le_refl]
  have z : (∑ i ∈ u.toFinset, ((e i * (L/i) : ℕ) : ℚ)) = load L e := by
    rw [load,Finsupp.sum,Nat.cast_sum]
    exact (sum_subset t fun i _ m => by simp [Finsupp.notMem_support_iff.mp m]).symm
  rw [value,layer,moment_score d _ b]
  dsimp only [L] at z
  simp only [Indicator.letter,z,polynomial,Polynomial.eval_prod,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,defect,error,L]

theorem split_defect (U : Mask) (m : j ∈ T) (e : Index) :
    error U j e * defect U (T.erase j) e = defect U T e :=
  mul_prod_erase T (fun h => error U h e) m

theorem scale_ne (v : ∀ i ∈ U, 1 < i) (T : Mask) (j : ℕ) : scale U T j ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i m h
  have f := Nat.cast_inj.mp (sub_eq_zero.mp h)
  exact (mem_erase.mp m).1
    (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (period_ne v)) f.symm)

theorem at_root (h : error U j e = 0) (T : Mask) :
    defect U (T.erase j) e = scale U T j := by
  simp only [defect,scale,error,error_zero.mp h]

theorem normalize (v : ∀ i ∈ U, 1 < i) (h : defect U T e * a = 0) :
    ∑ j ∈ T, defect U (T.erase j) e / scale U T j * a = a := by
  rcases mul_eq_zero.mp h with y|y
  · obtain ⟨j,m,z⟩ := prod_eq_zero_iff.mp y
    rw [sum_eq_single_of_mem j m,at_root z,div_self (scale_ne v _ _),one_mul]
    intro i _ n
    rw [defect,prod_eq_zero (mem_erase.mpr ⟨Ne.symm n,m⟩) z,zero_div,zero_mul]
  simp [y]

end
end Erdos1189.Synthesis
