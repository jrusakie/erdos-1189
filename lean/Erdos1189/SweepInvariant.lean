import Erdos1189.SweepAffine
/-! Read rows in increasing order and carry the right-hand side. Skips are permanent. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

variable [DecidableEq R] {F : List (Raw R)} {B : Raw R} {φ : R →+* K}

def unblocked (P : Collection) (S : Mask) := ∀ T ∈ P, ¬ T ⊆ S

instance (P : Collection) (S : Mask) : Decidable (unblocked P S) := by
  unfold unblocked
  infer_instance

abbrev State (R : Type) := Collection × List (Raw R × R)

def start (R : Type) : State R := (∅,[])

def visit (r : ℕ) (s : State R) (e : Index) : State R :=
  if unblocked s.1 e.support then
    let B := testRow r (bare s.2) e
    if (locate B).isNone then
      if tag r s.2 e = 0 then s else (insert e.support s.1,s.2)
    else (s.1,s.2 ++ [(B,tag r s.2 e)])
  else s

def scan (r : ℕ) (s : State R) (a : List Index) := a.foldl (visit r) s

def stable (φ : R →+* K) (r : ℕ) (H : Finset Index) (s : State R) :=
  (∀ l : Reader K, (∀ a ∈ H, l (vector K r a) = 0) →
      ∀ x, l (action φ (bare s.2) x) = l x) ∧
  (∀ a ∈ H, unblocked s.1 a.support → action φ (bare s.2) (vector K r a) = 0) ∧
   ∀ a ∈ H, unblocked s.1 a.support → response φ s.2 (vector K r a) = target K a

variable {s : State R}

theorem fresh (φ : R →+* K) (r : ℕ) : stable φ r ∅ (start R) :=
  ⟨fun _ _ _ => rfl,by simp,by simp⟩

theorem fresh_pivot (j : stable φ r H s)
    (q : locate (testRow r (bare s.2) e) ≠ none) :
    stable φ r (insert e H) (s.1,s.2 ++ [newPivot r s.2 e]) := by
  obtain ⟨f,w,v⟩ := j
  refine ⟨fun a y x => ?_,fun i h t => ?_,fun i h t => ?_⟩
  · have u := f a (fun i m => y i (mem_insert_of_mem m))
    have n : a (readOver φ Unit (testRow r (bare s.2) e)) = 0 := by
      rw [read_row,u,y _ (mem_insert_self ..)]
    rw [bare_append,action_next,LinearMap.comp_apply,ignored a n,u]
  · rw [bare_append]
    rcases mem_insert.mp h with rfl|m
    · exact test_kill ..
    rw [action_next,LinearMap.comp_apply,w i m t,map_zero]
  rcases mem_insert.mp h with rfl|m
  · exact exact_tag φ q
  rw [newPivot,response_more,w i m t,map_zero,add_zero]
  exact v i m t

theorem stay (j : stable φ r H s) (h : s.1 ⊆ P)
    (q : unblocked P e.support → action φ (bare s.2) (vector K r e) = 0 ∧
      response φ s.2 (vector K r e) = target K e) :
    stable φ r (insert e H) (P,s.2) := by
  obtain ⟨f,w,v⟩ := j
  refine ⟨fun a y => f a (fun i m => y i (mem_insert_of_mem m)),?_,?_⟩
  · intro i m t
    rcases mem_insert.mp m with rfl|z
    · exact (q t).1
    exact w i z (fun _ p => t _ (h p))
  intro i m t
  rcases mem_insert.mp m with rfl|z
  · exact (q t).2
  exact v i z (fun _ p => t _ (h p))

theorem stable_next (j : stable φ r H s) (e : Index) :
    stable φ r (insert e H) (visit r s e) := by
  unfold visit
  by_cases q : unblocked s.1 e.support
  · rw [ite_eq_left q]
    dsimp only
    cases t : locate (testRow r (bare s.2) e) with
    | none =>
      simp only [Option.isNone_none,ite_true]
      split
      next z =>
        have a := tag_read φ s.2 r e
        rw [z,map_zero,eq_comm,sub_eq_zero] at a
        exact stay j Subset.rfl (fun _ => ⟨(test_zero φ).mp t,a.symm⟩)
      exact stay j (subset_insert ..) (fun v => (v _ (mem_insert_self ..) Subset.rfl).elim)
    | some b =>
      exact fresh_pivot j (by rw [t]; simp)
  rw [ite_eq_right q]
  exact stay j Subset.rfl (fun g => (q g).elim)

end Erdos1189.Sweep
