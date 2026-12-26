import Erdos1189.FqMasks
import Erdos1189.FpMatch

namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

open Filter

variable {k x n j q L : ℕ} {S A D H : Mask} {c : Piece → ℕ}
    {a : Grid.Choice} {o : Option ℕ}

open Transport Direct

/-! The final evaluator. In the proof below Nat.find is used only to
reason about the first successful height. Neither it nor a covering
predicate occurs in the computation. -/
def execute (k : ℕ) : Report × ℕ :=
  if 5 ≤ k then Fp.countedLoop safeScan k (3 * 2^(k-3)) 1 else ((none,0),0)

def value (k : ℕ) := (execute k).1.1.map height

theorem recorded (k : ℕ) : (execute k).1 = safeRun k := by
  rw [execute,safeRun]
  split
  · exact Fp.countedLoop_eq ..
  · rfl

theorem no_answer (l : k < 5) : value k = none := by simp [value,execute,not_le.mpr l]

theorem optimum (l : 5 ≤ k) :
    ∃ A, (execute k).1.1 = some A ∧ IsIrreducibleCoveringSet A ∧ A.card = k ∧
      IsLeast (largestModulus k) (height A) := by
  have z := sharp_maximum k l
  have e : ∃ n, n ∈ largestModulus k := ⟨_,z.1⟩
  have h : IsLeast (largestModulus k) (Nat.find e) := ⟨Nat.find_spec e,fun _ m => Nat.find_min' e m⟩
  have r := z.2 h.1
  obtain ⟨A,b,t,c,y⟩ := loop_ok safe_ok l h
    (show 1 ≤ _ from le_trans (by omega) (size_lower h.1)) (show _ < 1+3*2^(k-3) by omega)
  rw [recorded,safeRun,ite_eq_left l]
  exact ⟨A,b,t,c,y.symm ▸ h⟩

theorem value_iff : value k = some x ↔ IsLeast (largestModulus k) x := by
  rcases lt_or_ge k 5 with l|l
  · rw [no_answer l]
    refine iff_of_false (by simp) ?_
    rintro ⟨⟨D,s,c,_⟩,_⟩
    exact l.not_ge ((admissible_size k).mp ⟨D,s,c⟩)
  obtain ⟨A,t,_,_,m⟩ := optimum l
  rw [value,t,Option.map_some,Option.some.injEq]
  exact ⟨fun h => h ▸ m,fun h => m.unique h⟩

theorem threshold_iff :
    (∃ n ≤ x, value k = some n) ↔
      ∃ D : Mask, IsIrreducibleCoveringSet D ∧ D.card = k ∧ ∀ d ∈ D, d ≤ x := by
  constructor
  · rintro ⟨n,h,v⟩
    obtain ⟨D,t,c,g⟩ := (value_iff.mp v).1
    exact ⟨D,t,c,fun _ m => (g.2 m).trans h⟩
  · rintro ⟨D,t,c,g⟩
    obtain ⟨A,_,_,_,m⟩ := optimum ((admissible_size k).mp ⟨D,t,c⟩)
    exact ⟨_,(m.2 ⟨D,t,c,at_height t.1.nonempty⟩).trans (height_le g),value_iff.mpr m⟩

theorem value_fc (l : 5 ≤ k) : value k = some (erdos_1189.parts.ii.answer k).1 :=
  value_iff.mpr (Dense.answer_least l)

theorem joint_saving (q L : ℕ) : ∀ᶠ k : ℕ in atTop,
    L*((execute k).2 + (execute k).1.2.card) < (Shell.stock k-q).choose k := by
  have g : execute = matchingRun := by funext k; rw [execute,safe_eq,matchingRun]
  simp only [g,matchingRun_eq]
  exact matching_and_scans q L

end
end Erdos1189.Fixed
