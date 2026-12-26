import Erdos1189.AdaptiveEffects
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! Inductive invariant on the supports actually touched by the algorithm. -/

variable [DecidableEq R] {f : Solver R} {s : Data R}

def guard (U : Mask) (k r : ℕ) (s : Data R) :=
  (∀ T ∈ held s, T ⊆ U ∧ T.card ≤ k ∧ ∀ c, fails U k r s c → ¬ c.support ⊆ T) ∧
  (∀ T ∈ s.1, r = k+1 → IsCoveringSet T) ∧
  (∀ A ∈ s.1, ∀ T ∈ s.1, ¬ A ⊂ T)

def emptyData (R : Type) : Data R := (∅,[])

theorem held_empty (R : Type) [Field R] [DecidableEq R] : held (emptyData R) = ∅ := by
  simp [emptyData,held,active]

theorem guard_empty (R : Type) [Field R] [DecidableEq R] (U : Mask) (k r : ℕ) :
    guard U k r (emptyData R) := by
  simp [guard,emptyData,held,active]

theorem new_set (d : guard U k r s) (g : lowest U k r s S) :
    ∀ T ∈ held s, ¬ S ⊆ T := by
  obtain ⟨e,m,rfl⟩ := g.1
  exact fun T h => (d.1 T h).2.2 _ m

theorem unused (d : guard U k r s) (g : lowest U k r s S) : S ∉ held s :=
  fun h => new_set d g S h Subset.rfl

theorem next (v : ∀ i ∈ U, 1 < i) (j : solves U k r f)
    (d : guard U k r s) (g : lowest U k r s S) : guard U k r (update f s S) := by
  obtain ⟨l,h,t⟩ := within g
  have p := effects v j g
  constructor
  · rw [recorded v j g (unused d g)]
    intro T m
    rcases mem_insert.mp m with rfl|a
    · exact ⟨l,h,fun _ c => (later g p c).2⟩
    obtain ⟨b,x,y⟩ := d.1 T a
    refine ⟨b,x,fun c z q => ?_⟩
    rcases p c z with ⟨w,_⟩|r
    · exact y c w q
    exact new_set d g T a (r.1.trans q)
  have b := j S l s.2
  rw [update]
  cases z : f S s.2 with
  | some B => exact d.2
  | none =>
    rw [z] at b
    constructor
    · intro T m
      rcases mem_insert.mp m with rfl|a
      · exact b
      exact d.2.1 T a
    intro A m T n q
    rcases mem_insert.mp m with rfl|a <;> rcases mem_insert.mp n with rfl|b
    · exact q.2 Subset.rfl
    · exact new_set d g T (membership.mpr (.inl b)) q.1
    · exact t _ a q.1
    exact d.2.2 _ a _ b q

end Erdos1189.Adaptive
