import Erdos1189.AdaptiveChange
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! Each successful nontrivial patch actually introduces a nonzero
coefficient. The support charged to a round is visible in the output. -/

variable {B C' : Raw R} {f : Solver R} {s t' : Data R}

def occurs (B : Raw R) (S : Mask) :=
  ∃ b : Index, b.support = S ∧ weight B b ≠ 0

theorem used (g : lowest U k r s S) (v : ∀ i ∈ U, 1 < i)
    (h : onlyOn s.2 B S) (c : cleared S k r B) (a : ¬occurs s.2 S) : occurs B S := by
  by_contra z
  have t : weight B = weight s.2 := by
    funext b
    by_cases q : b.support = S
    · exact (Classical.byContradiction fun p => z ⟨b,q,p⟩ : weight B b = 0).trans
        (Classical.byContradiction fun p => a ⟨b,q,p⟩ : weight s.2 b = 0).symm
    exact h _ q
  obtain ⟨e,m,q⟩ := g.1
  apply m.2.2.2
  rw [←t]
  exact c e ((old_iff (within g).1 v).mpr ⟨m.1,q.subset⟩) q

variable [DecidableEq R]

def held (s : Data R) :=
  s.1 ∪ ((active s.2).toFinset.filter (fun b => weight s.2 b ≠ 0)).image Finsupp.support

theorem membership : S ∈ held s ↔ S ∈ s.1 ∨ occurs s.2 S := by
  rw [held,mem_union,mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨b,g,h⟩
    exact ⟨b,h,(mem_filter.mp g).2⟩
  rintro ⟨b,h,g⟩
  exact ⟨b,mem_filter.mpr ⟨List.mem_toFinset.mpr ((finite s.2).2 _ g),g⟩,h⟩

theorem grows (g : lowest U k r s S) (v : ∀ i ∈ U, 1 < i)
    (h : onlyOn s.2 B S) (c : cleared S k r B) (a : S ∉ held s) :
    held (s.1,B) = insert S (held s) := by
  ext T
  rw [membership,mem_insert,membership]
  by_cases q : T = S
  · subst T
    exact iff_of_true (.inr (used g v h c (fun t => a (membership.mpr (.inr t))))) (.inl rfl)
  rw [or_iff_right q]
  apply or_congr_right
  exact ⟨fun ⟨b,t,n⟩ => ⟨b,t,by rw [←h b (by rw [t]; exact q)]; exact n⟩,
    fun ⟨b,t,n⟩ => ⟨b,t,by change weight B b ≠ 0; rwa [h b (by rw [t]; exact q)]⟩⟩

theorem emits (s : Data R) (S : Mask) : held (insert S s.1,s.2) = insert S (held s) := by
  simp [held]

end Erdos1189.Adaptive
