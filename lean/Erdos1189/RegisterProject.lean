import Erdos1189.RegisterSpace
namespace Erdos1189.Register
open Finset Matrix
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]

/-! Completeness of the matrix check. No condition on the characteristic. -/

variable (M : Machine K α) (d : ℕ → Finset α)

def space (u : List ℕ) :=
  Submodule.span K {v | ∃ a : ℕ → α, accepts d u a ∧ v = read M a u}

theorem projection (u : List ℕ) :
    ∃ C : Matrix M.state M.state K,
      (∀ v, C *ᵥ v ∈ space M d u) ∧ (∀ v ∈ space M d u, C *ᵥ v = v) := by
  obtain ⟨Q,h⟩ := Submodule.exists_isCompl (space M d u)
  refine ⟨LinearMap.toMatrix' ((space M d u).projection Q h),?_,?_⟩
  · intro v
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_mem h v
  intro v m
  rw [LinearMap.toMatrix'_mulVec]
  exact Submodule.projection_apply_left h ⟨v,m⟩

theorem maps (i : ℕ) (f : i ∉ u) (t : α) (h : t ∈ d i)
    (v : M.state → K) (m : v ∈ space M d u) : M.turn i t *ᵥ v ∈ space M d (i::u) := by
  induction m using Submodule.span_induction with
  | zero => simp
  | add v w _ _ a b => rw [mulVec_add]; exact Submodule.add_mem _ a b
  | smul a v _ l => rw [mulVec_smul]; exact Submodule.smul_mem _ _ l
  | mem v p =>
    obtain ⟨a,g,rfl⟩ := p
    have e (j) (m : j ∈ u) : Function.update a i t j = a j :=
      Function.update_of_ne (show j ≠ i from fun s => f (s ▸ m)) _ _
    apply Submodule.subset_span
    refine ⟨Function.update a i t,?_,?_⟩
    · intro j y
      rcases List.mem_cons.mp y with rfl|b
      · rwa [Function.update_self]
      rw [e j b]
      exact g j b
    rw [read,Function.update_self,read_ext M e]

theorem kills_space (h : zeroTest M d u) (v : M.state → K) (m : v ∈ space M d u) :
    M.first ⬝ᵥ v = 0 := by
  induction m using Submodule.span_induction with
  | zero => simp
  | add v w _ _ a b => rw [dotProduct_add,a,b,add_zero]
  | smul a v _ l => rw [dotProduct_smul,l,smul_zero]
  | mem v p =>
    obtain ⟨a,g,rfl⟩ := p
    exact h a g

theorem complete [Nonempty α] (n : u.Nodup) (h : zeroTest M d u) :
    ∃ C, checks M d C u := by
  choose C m f using projection M d
  refine ⟨C,?_,?_⟩
  · clear h
    induction u with
    | nil =>
      apply f
      exact Submodule.subset_span ⟨fun _ => Classical.arbitrary _,by simp [accepts],rfl⟩
    | cons i u ih =>
      obtain ⟨y,z⟩ := List.nodup_cons.mp n
      refine ⟨ih z,fun t s => ?_⟩
      apply mulVec_injective
      funext v
      rw [←mulVec_mulVec,←mulVec_mulVec]
      exact f _ _ (maps M d i y _ s _ (m u v))
  funext j
  have v := kills_space M d h _ (m u (Pi.single j 1))
  rw [dotProduct_mulVec,dotProduct_single,mul_one] at v
  exact v

theorem test_iff [Nonempty α] (n : u.Nodup) :
    (∃ C, checks M d C u) ↔ zeroTest M d u :=
  ⟨fun ⟨_,h⟩ => sound h,complete M d n⟩

end
end Erdos1189.Register
