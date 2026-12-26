import Erdos1189.DiagonalCube
/-! Compute the union of the supports of the left nullspace by one elimination. -/
namespace Erdos1189.Row
open Finset Erdos1189.Span Erdos1189.Phase
variable {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : ℂ}

section
variable {R : Type} [Field R] [DecidableEq R] {C : Raw R} {F : List (Raw R)}

def pivots : ℕ → List (Raw R) → List (Raw R)
  | 0,_ => []
  | _+1,[] => []
  | n+1,p::F => p :: pivots n (F.map (cancel p))

def residual : List (Raw R) → Raw R → Raw R
  | [],X => X
  | p::l,X => residual l (cancel p X)

theorem one_elimination (f : F.length < n) :
    (locate (residual (pivots n F) C)).isNone = reduceCol n F C := by
  induction n generalizing F C with
  | zero => omega
  | succ n ih =>
    cases F with
    | nil => rfl
    | cons p F =>
      rw [pivots,residual,reduceCol]
      exact ih (by simp only [List.length_map]; simpa using f)

end

def marked (U : Finset ℕ) (k : ℕ) : Finset Index :=
  let M := diagonal U k
  let G := pivots (M.length+1) M
  ((rows U k).filter (fun e => !(locate (residual G [(e,1)])).isNone)).toFinset

theorem mem_marked (p : ∀ i ∈ U, 1 < i) :
    e ∈ marked U k ↔ On U k (k+1) (period U) e ∧ IsCoveringSet e.support := by
  unfold marked
  dsimp only
  rw [List.mem_toFinset,List.mem_filter,one_elimination (Nat.lt_succ_self _),Bool.not_eq_true']
  rw [←mem_rows]
  exact and_congr_right (fun m => flagged_iff p m)

def hitSets (U : Finset ℕ) (k : ℕ) := (marked U k).image Finsupp.support

theorem hit_wins (p : ∀ i ∈ U, 1 < i) (h : S ∈ hitSets U k) :
    S ⊆ U ∧ S.card ≤ k ∧ IsCoveringSet S := by
  obtain ⟨e,g,rfl⟩ := mem_image.mp h
  obtain ⟨q,y⟩ := (mem_marked p).mp g
  exact ⟨q.1.1,q.1.2,y⟩

theorem hit_complete (p : ∀ i ∈ U, 1 < i) (s : S ⊆ U) (t : S.card ≤ k)
    (h : IsIrreducibleCoveringSet S) : S ∈ hitSets U k := by
  obtain ⟨e,q,g⟩ := irred_pattern p s t h
  exact mem_image.mpr ⟨e,(mem_marked p).mpr ⟨q,by rw [g]; exact h.1⟩,g⟩

def minimal (U : Finset ℕ) (k : ℕ) :=
  let F := hitSets U k
  F.filter fun S => ∀ T ∈ F, ¬T ⊂ S

theorem minimal_iff (p : ∀ i ∈ U, 1 < i) :
    S ∈ minimal U k ↔ S ⊆ U ∧ S.card ≤ k ∧ IsIrreducibleCoveringSet S := by
  constructor
  · intro l
    obtain ⟨y,h⟩ := mem_filter.mp l
    obtain ⟨s,t,v⟩ := hit_wins p y
    refine ⟨s,t,v,fun A a r => ?_⟩
    obtain ⟨T,q,w⟩ := reduce_to_irreducible r
    have e : T ⊂ S := ⟨q.trans a.1,fun u => a.2 (u.trans q)⟩
    exact h T (hit_complete p (e.1.trans s) ((card_le_card e.1).trans t) w) e
  · rintro ⟨s,t,h⟩
    exact mem_filter.mpr ⟨hit_complete p s t h,fun T q e => h.2 T e (hit_wins p q).2.2⟩
end Erdos1189.Row
