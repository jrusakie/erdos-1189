import Erdos1189.RegisterProject
namespace Erdos1189.Selective
open Finset
noncomputable section
open scoped Classical
variable {α V : Type} [AddCommGroup V] [Module ℚ V] {l : List α} {x y : α}
    {f : α → V} {c : α → ℚ}

/-! Keep a spanning set, giving preference to the end of the list.
The only test is linear dependence over the rationals. -/

def span (f : α → V) (l : List α) := Submodule.span ℚ {v | ∃ x ∈ l, v = f x}

def thin (f : α → V) : List α → List α
  | [] => []
  | x::l =>
    let t := thin f l
    if f x ∈ span f t then t else x::t

theorem member (m : x ∈ thin f l) : x ∈ l := by
  induction l with
  | nil => exact m
  | cons y l ih =>
    rw [thin] at m
    split at m
    · exact List.mem_cons_of_mem _ (ih m)
    exact List.mem_cons.mpr ((List.mem_cons.mp m).imp_right ih)

theorem tail (x : α) (m : y ∈ thin f l) : y ∈ thin f (x::l) := by
  simp only [thin]
  split
  · exact m
  exact List.mem_cons_of_mem _ m

theorem contained (f : α → V) (m : x ∈ l) : f x ∈ span f l :=
  Submodule.subset_span (show f x ∈ {v | ∃ y ∈ l, v = f y} from ⟨x,m,rfl⟩)

theorem extends_space (f : α → V) (l : List α) (x : α) :
    span f l ≤ span f (x::l) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,m,rfl⟩
  exact contained f (List.mem_cons_of_mem _ m)

theorem dimension [Module.Finite ℚ V] (f : α → V) (l : List α) :
    (thin f l).length ≤ Module.finrank ℚ (span f (thin f l)) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    by_cases t : f x ∈ span f (thin f l)
    · rw [show thin f (x::l) = thin f l from by simp [thin,t]]
      exact ih
    · rw [show thin f (x::l) = x::thin f l from by simp [thin,t]]
      apply Nat.succ_le_of_lt (lt_of_le_of_lt ih ?_)
      by_contra n
      have j := Submodule.eq_of_le_of_finrank_le (extends_space f (thin f l) x)
        (le_of_not_gt n)
      exact t (j.symm ▸ contained f (List.mem_cons_self (a:=x) (l:=thin f l)))

theorem size [Module.Finite ℚ V] (f : α → V) (l : List α) :
    (thin f l).length ≤ Module.finrank ℚ V :=
  (dimension f l).trans (Submodule.finrank_le _)

theorem represented (x : α) (f : α → V) (l : List α) :
    f x ∈ span f (thin f (x::l)) := by
  simp only [thin]
  split
  · assumption
  exact contained _ List.mem_cons_self

theorem envelope (f : α → V) (l : List α) :
    span f (thin f l) = span f l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨z,m,rfl⟩
      exact contained _ (member m)
    apply Submodule.span_le.mpr
    rintro _ ⟨z,m,rfl⟩
    rcases List.mem_cons.mp m with rfl|b
    · exact represented z f l
    have h : f z ∈ span f (thin f l) := ih.symm ▸ contained f b
    rw [thin]
    split
    · exact h
    exact extends_space f _ _ h


end
end Erdos1189.Selective
