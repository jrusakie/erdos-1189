import Erdos1189.AdaptiveHeld
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! Only proper supersets of the selected support can acquire new failures.
An emitted set is blocked permanently. -/

variable {f : Solver R} {s t' : Data R}

def update (f : Solver R) (s : Data R) (S : Mask) : Data R :=
  match f S s.2 with
  | none => (insert S s.1, s.2)
  | some B => (s.1, B)

def preserves (U : Mask) (k r : ℕ) (s t : Data R) (S : Mask) :=
  ∀ c, fails U k r t c →
    (fails U k r s c ∧ ¬ S ⊆ c.support) ∨ S ⊂ c.support

theorem effects (v : ∀ i ∈ U, 1 < i) (j : solves U k r f) (g : lowest U k r s S) :
    preserves U k r s (update f s S) S := by
  intro c z
  have t := (within g).1
  have p := j S t s.2
  rw [update] at z
  cases h : f S s.2 with
  | none =>
    rw [h] at z
    obtain ⟨a,b,d,l⟩ := z
    exact .inl ⟨⟨a,b,fun _ m => d _ (mem_insert_of_mem m),l⟩,d S (mem_insert_self ..)⟩
  | some B =>
    rw [h] at z p
    obtain ⟨a,b,d,l⟩ := z
    change amountDue r (weight B) c ≠ _ at l
    by_cases q : S ⊆ c.support
    · exact .inr ⟨q,fun y => l (p.2 _ ((old_iff t v).mpr ⟨a,y⟩) (Subset.antisymm y q))⟩
    rw [same_due p.1 q] at l
    exact .inl ⟨⟨a,b,d,l⟩,q⟩

theorem later (g : lowest U k r s S) (p : preserves U k r s t' S)
    (h : fails U k r t' c) : S.card ≤ c.support.card ∧ ¬ c.support ⊆ S := by
  rcases p c h with ⟨a,z⟩|t
  · have l := g.2 _ a
    exact ⟨l,fun y => z (eq_of_subset_of_card_le y l).symm.subset⟩
  exact ⟨card_le_card t.1,t.2⟩

variable [DecidableEq R]

theorem recorded (v : ∀ i ∈ U, 1 < i) (j : solves U k r f) (g : lowest U k r s S)
    (a : S ∉ held s) :
    held (update f s S) = insert S (held s) := by
  have p := j S (within g).1 s.2
  rw [update]
  cases h : f S s.2 with
  | none => exact emits s S
  | some B => rw [h] at p; exact grows g v p.1 p.2 a

end Erdos1189.Adaptive
