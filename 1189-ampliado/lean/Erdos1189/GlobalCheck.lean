import Erdos1189.GlobalLearn
namespace Erdos1189.Global
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}

/-! It is enough to confirm the positive outputs. This direction does
not assume that the depth suffices for arbitrary subproblems. -/

theorem keeps (k x r j n : ℕ) (P : Collection) : P ⊆ (learn k x r j n P).1 := by
  induction n generalizing P with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [learn]
    split
    · dsimp only
      split
      · split
        · exact Subset.rfl
        exact (subset_insert ..).trans (ih _)
      exact Subset.rfl
    exact Subset.rfl

theorem bad (P : Collection) : ¬ positives (P,some ∅) := by
  intro t
  exact (t.2 _ rfl).nonempty.ne_empty rfl

theorem correct (l : learned k x j P) (t : 2^(Sweep.stock k x).card < n + P.card)
    (q : adequate k x r ∨ positives (learn k x r j n P)) :
    finalState k x r j (learn k x r j n P) := by
  induction n generalizing P with
  | zero =>
    have d : P ⊆ (Sweep.stock k x).powerset := fun _ h => mem_powerset.mpr (l _ h).1
    rw [zero_add,←card_powerset] at t
    exact False.elim (not_lt_of_ge (card_le_card d) t)
  | succ n ih =>
    rw [learn] at q ⊢
    by_cases h : conflict k r P (Sweep.stock k x)
    · rw [ite_eq_left h] at q ⊢
      dsimp only at q ⊢
      let S := first k x r P
      by_cases a : S.card ≤ k ∧ unblocked P S
      · rw [ite_eq_left a] at q ⊢
        by_cases e : j ≤ S.card
        · rw [ite_eq_left e] at q ⊢
          have p := q.elim (fun d => at_first d h) (fun d => ⟨a.1,a.2,d.2 S rfl⟩)
          exact yes l h p e
        rw [ite_eq_right e] at q ⊢
        have m : S ∉ P := fun u => a.2 S u Subset.rfl
        have p : opportunity k P S := q.elim (fun d => at_first d h)
          (fun d => ⟨a.1,a.2,d.1 S (keeps _ _ _ _ _ _ (mem_insert_self ..))⟩)
        apply ih (next l h p e) _ q
        rw [card_insert_of_notMem m]
        omega
      rw [ite_eq_right a] at q
      obtain ⟨b,y,_⟩ := at_first (q.resolve_right (bad _)) h
      exact False.elim (a ⟨b,y⟩)
    rw [ite_eq_right h]
    exact no l h

theorem accepted (a : adequate k x r ∨ positives (execute k x r j)) :
    finalState k x r j (execute k x r j) :=
  correct (by simp [learned]) (Nat.lt_succ_self _) a

theorem produced {z : Report} (a : finalState k x r j z) : positives z := by
  refine ⟨fun _ m => (a.1 _ m).2.2.2.1,fun T m => ?_⟩
  have g := a.2
  rw [show z.2 = some T from m] at g
  exact g.1.2.2.2.1

theorem sufficient (a : adequate k x r) (j : ℕ) : positives (execute k x r j) :=
  produced (accepted (.inl a))

end Erdos1189.Global
