import Erdos1189.AdaptiveInvariant
namespace Erdos1189.Search
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t M : List Index} {H : Finset Index} {P : Collection}

/-! Keep a spanning set within each grade. No list of possible
configurations of a fixed grade is needed in advance. -/

variable {G : Type} [DecidableEq G] [DecidableEq R]
    (group : Index → G) (f : Index → Raw R)

def part (g : G) (a : List Index) := a.filter (fun e => decide (group e = g))

def compact : List Index → List Index
  | [] => []
  | e::a =>
    let t := compact a
    if accepts ((part group (group e) t).map f) (f e) then t else e::t

theorem member (m : e ∈ compact group f a) : e ∈ a := by
  induction a with
  | nil => exact m
  | cons c a ih =>
    rw [compact] at m
    split at m
    · exact List.mem_cons_of_mem _ (ih m)
    exact (List.mem_cons.mp m).elim (fun p => by simp [p]) (fun p => List.mem_cons_of_mem _ (ih p))

theorem retain (l : Reader R) (m : e ∈ a)
    (n : l (readOver (RingHom.id R) Unit (f e)) ≠ 0) :
    ∃ b ∈ compact group f a, group b = group e ∧ l (readOver (RingHom.id R) Unit (f b)) ≠ 0 := by
  induction a with
  | nil => simp at m
  | cons i a ih =>
    rw [compact]
    rcases List.mem_cons.mp m with rfl|u
    · split
      next h =>
        by_contra! p
        have j : spaceOver (RingHom.id R) Unit
            ((part group (group e) (compact group f a)).map f) ≤ LinearMap.ker l := by
          apply Submodule.span_le.mpr
          rintro _ ⟨B,m,rfl⟩
          obtain ⟨b,t,rfl⟩ := List.mem_map.mp m
          obtain ⟨c,y⟩ := List.mem_filter.mp t
          exact p _ c (of_decide_eq_true y)
        exact n (j ((accepts_over _ _).mp h))
      exact ⟨e,List.mem_cons_self,rfl,n⟩
    obtain ⟨b,x,y,z⟩ := ih u
    split
    · exact ⟨b,x,y,z⟩
    exact ⟨b,List.mem_cons_of_mem _ x,y,z⟩

end Erdos1189.Search
