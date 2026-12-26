import Erdos1189.RelativePitch
/-! Count simultaneous eigenvalue strings without assuming commutation
of any two shifts, or even linearity of the chosen lifts. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

variable {V A : Type} [AddCommGroup V] [Module K V]
  {W : Submodule K V} {o : V} {M : A → V → V}

def string (W : Submodule K V) (o : V) (M : A → V → V) (f : A → K) :=
  ∃ l : V →ₗ[K] K, l o = 1 ∧ W ≤ LinearMap.ker l ∧
    ∀ a x, l (M a x) = f a * l x

def strings (W : Submodule K V) (o : V) (M : A → V → V) := {f | string W o M f}

variable {T : Type} {f : T → A → K} {l : T → V →ₗ[K] K}

theorem delta (h : Function.Injective f) (z : ∀ i, l i o = 1)
    (w : ∀ i a x, l i (M a x) = f i a * l i x) (t : T) (s : Finset T) :
    ∃ x, l t x = 1 ∧ ∀ i ∈ s, i ≠ t → l i x = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨o,z _,by simp⟩
  | @insert i s n ih =>
    obtain ⟨x,b,c⟩ := ih
    by_cases v : i = t
    · exact ⟨x,b,fun j g r => c _ ((mem_insert.mp g).resolve_left (fun e => r (e.trans v))) r⟩
    obtain ⟨a,y⟩ := Function.ne_iff.mp (h.ne (Ne.symm v))
    refine ⟨(f t a - f i a)⁻¹ • (M a x - f i a • x),?_,fun j g r => ?_⟩
    · rw [map_smul,map_sub,w,map_smul,b,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
        inv_mul_cancel₀ (sub_ne_zero.mpr y)]
    rw [map_smul,map_sub,w,map_smul,smul_eq_mul]
    rcases mem_insert.mp g with rfl|e
    · simp
    simp only [c _ e r,mul_zero,smul_zero,sub_zero]

theorem budget [Fintype T] [Module.Finite K V]
    (h : Function.Injective f) (p : ∀ i, string W o M (f i)) :
    Fintype.card T ≤ defect W := by
  choose l z g w using p
  let L : V →ₗ[K] (T → K) := LinearMap.pi l
  have t : W ≤ LinearMap.ker L := by
    intro x m
    apply LinearMap.mem_ker.mpr
    funext j
    exact LinearMap.mem_ker.mp (g j m)
  have s : Function.Surjective (W.liftQ L t) := by
    intro y
    choose x m using fun i => delta h z w i univ
    refine ⟨Submodule.Quotient.mk (∑ i, y i • x i),?_⟩
    rw [Submodule.liftQ_apply]
    funext i
    change l i (∑ j, y j • x j) = y i
    rw [map_sum,sum_eq_single i]
    · rw [map_smul,(m i).1,smul_eq_mul,mul_one]
    · intro j _ r
      rw [map_smul,(m j).2 _ (mem_univ i) (Ne.symm r),smul_zero]
    · simp
  simpa only [Module.finrank_pi,defect] using LinearMap.finrank_le_finrank_of_surjective s

theorem finite_strings [Module.Finite K V] (W : Submodule K V) (o : V) (M : A → V → V) :
    (strings W o M).Finite := by
  by_contra v
  obtain ⟨s,t,u⟩ := Set.Infinite.exists_subset_card_eq v (defect W + 1)
  have r := budget (f:=fun i : ↥s => i.val) Subtype.val_injective
    (W:=W) (o:=o) (M:=M) (fun i => t i.property)
  rw [Fintype.card_coe,u] at r
  omega

theorem string_limit [Module.Finite K V] (W : Submodule K V) (o : V) (M : A → V → V) :
    (strings W o M).ncard ≤ defect W := by
  let _ := (finite_strings W o M).fintype
  rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact budget (f:=fun i : ↥(strings W o M) => i.val) Subtype.val_injective
    (W:=W) (o:=o) (M:=M) (fun i => i.property)

end
end Erdos1189.Spectral
