import Erdos1189.PivotSelect
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace Erdos1189.Pivot
open Finset
noncomputable section
open scoped Classical
variable {K V α ι : Type} [Field K] [AddCommGroup V] [Module K V]
    {f : α → V} {R : V →ₗ[K] V} {g : V →ₗ[K] K}
    {G : List (V →ₗ[K] K)} {l : List α} {x y : α}

/-! Each successful step removes a dimension from the image through
ALL probes, even if the procedure uses only a short list of them. -/

variable [Fintype ι] {P : Submodule K (ι → K)} {B : V →ₗ[K] (ι → K)}

theorem fall (e : findRow G (R (f x)) = some g)
    (b : ∀ h ∈ G, ∃ i, ∀ v, B v i = h v)
    (t : ∀ y ∈ x::l, B (R (f y)) ∈ P) :
    ∃ Q : Submodule K (ι → K), Module.finrank K Q < Module.finrank K P ∧
      ∀ y ∈ l, B (next R (R (f x)) g (f y)) ∈ Q := by
  obtain ⟨m,n⟩ := present e
  obtain ⟨i,h⟩ := b g m
  have a := t x List.mem_cons_self
  refine ⟨P ⊓ LinearMap.ker (LinearMap.proj i),?_,?_⟩
  · apply Submodule.finrank_lt_finrank_of_lt
    refine ⟨inf_le_left,fun w => n ?_⟩
    rw [←h]
    exact (w a).2
  intro y u
  constructor
  · rw [move,map_sub,map_smul]
    exact P.sub_mem (t y (List.mem_cons_of_mem _ u)) (P.smul_mem _ a)
  change B _ i = 0
  rw [h,removed R n]

theorem length_le (b : ∀ h ∈ G, ∃ i, ∀ v, B v i = h v)
    (t : ∀ y ∈ l, B (R (f y)) ∈ P) :
    (steps f G l R).length ≤ Module.finrank K P := by
  induction l generalizing R P with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [steps]
    cases e : findRow G (R (f x)) with
    | none => exact ih (fun y m => t y (List.mem_cons_of_mem _ m))
    | some g =>
      obtain ⟨Q,h,w⟩ := fall e b t
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih w) h)

def probes (K ι : Type) [Field K] [Fintype ι] : List ((ι → K) →ₗ[K] K) :=
  univ.toList.map (fun i => LinearMap.proj i)

theorem basic (i : ι) : (LinearMap.proj i : (ι → K) →ₗ[K] K) ∈ probes K ι :=
  List.mem_map.mpr ⟨i,mem_toList.mpr (mem_univ _),rfl⟩

theorem limit (f : α → ι → K) (l : List α) :
    (solve f (probes K ι) l).length ≤ Fintype.card ι := by
  have t := length_le (B:=LinearMap.id) (G:=probes K ι) (P:=⊤)
    (f:=f) (R:=LinearMap.id) (l:=l)
    (by
      intro g h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨i,fun _ => rfl⟩)
    (fun _ _ => Submodule.mem_top)
  simpa only [solve,finrank_top,Module.finrank_pi] using t

end
end Erdos1189.Pivot
