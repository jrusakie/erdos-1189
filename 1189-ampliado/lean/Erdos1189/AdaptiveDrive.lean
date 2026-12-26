import Erdos1189.AdaptiveGuard
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! Each round issues one unblocked support and leaves an observable
trace. The running count equals the increase in that footprint. -/

variable [DecidableEq R] {f : Solver R} {s : Data R}

def drive (U : Mask) (k r : ℕ) (f : Solver R) : ℕ → Data R → ℕ × Data R
  | 0,s => (0,s)
  | n+1,s =>
    match choose U k r s with
    | none => (0,s)
    | some e =>
      let y := drive U k r f n (update f s e.support)
      (y.1+1,y.2)

def run (U : Mask) (k r : ℕ) (f : Solver R) (s : Data R) :=
  drive U k r f (2^U.card + 1) s

def successful (U : Mask) (k r : ℕ) (s : Data R) (t : ℕ × Data R) :=
  guard U k r t.2 ∧ confirms k r U t.2.1 (weight t.2.2) ∧
  (held s).card + t.1 = (held t.2).card ∧ held s ⊆ held t.2

theorem drive_ok (v : ∀ i ∈ U, 1 < i) (j : solves U k r f) (d : guard U k r s)
    (l : 2^U.card < n + (held s).card) : successful U k r s (drive U k r f n s) := by
  induction n generalizing s with
  | zero =>
    have t : held s ⊆ U.powerset := fun _ h => mem_powerset.mpr (d.1 _ h).1
    rw [zero_add,←card_powerset] at l
    exact False.elim (not_lt_of_ge (card_le_card t) l)
  | succ n ih =>
    rw [drive]
    cases z : choose U k r s with
    | none => exact ⟨d,Search.confirms_all (finite s.2) z,rfl,Subset.rfl⟩
    | some e =>
      have g := chosen z
      have u := unused d g
      have t := recorded v j g u
      have a : (held (update f s e.support)).card = (held s).card + 1 := by
        rw [t,card_insert_of_notMem u]
      obtain ⟨d',c,h,y⟩ := ih (next v j d g) (by omega)
      refine ⟨d',c,?_,Subset.trans ?_ y⟩
      · rw [a] at h
        rw [←h]
        dsimp only
        omega
      rw [t]
      exact subset_insert ..

theorem run_ok (v : ∀ i ∈ U, 1 < i) (j : solves U k r f) (d : guard U k r s) :
    successful U k r s (run U k r f s) :=
  drive_ok v j d (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..))

theorem rounds (v : ∀ i ∈ U, 1 < i) (j : solves U k r f) :
    (run U k r f (emptyData R)).1 = (held (run U k r f (emptyData R)).2).card := by
  have t := (run_ok v j (guard_empty R _ _ _)).2.2.1
  rwa [held_empty,card_empty,zero_add] at t

end Erdos1189.Adaptive
