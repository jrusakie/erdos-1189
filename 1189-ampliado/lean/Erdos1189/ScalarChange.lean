import Erdos1189.MarkKernel
import Erdos1189.HereditaryRank
/-! Change scalars on raw unit entries before elimination. -/
namespace Erdos1189.Modular
open Finset Erdos1189.Span Erdos1189.Row Erdos1189.Phase
variable {R K : Type} [Field R] [Field K] {L k m i j n r d p : ℕ} {S T U D : Finset ℕ}
    {u : List ℕ} {b c e : Index} {ξ : K} {C : Col} {F : List Col}

def Ones (F : List Col) : Prop := ∀ C ∈ F, ∀ t ∈ C, t.2 = 1

def castUnit (R : Type) [Field R] (C : Col) : Raw R :=
  C.map fun t => (t.1,1)

theorem read_unit (φ : R →+* K) (Z : Type) (h : ∀ t ∈ C, t.2 = 1) :
    readOver φ Z (castUnit R C) = parse K Z C := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    rcases a with ⟨b,t⟩
    have e : t = 1 := h _ List.mem_cons_self
    rw [show castUnit R ((b,t)::C) = (b,1)::castUnit R C from rfl, readOver,parse,
      ih (fun _ m => h _ (List.mem_cons_of_mem _ m)),e,Rat.cast_one,map_one]

theorem change_space (φ : R →+* K) (Z : Type) (h : Ones F) :
    spaceOver φ Z (F.map (castUnit R)) = space K Z F := by
  apply congrArg (Submodule.span K)
  ext x
  constructor
  · rintro ⟨C,m,rfl⟩
    obtain ⟨B,v,rfl⟩ := List.mem_map.mp m
    exact ⟨_,v,(read_unit φ Z (h B v)).symm⟩
  · rintro ⟨C,m,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨C,m,rfl⟩,read_unit φ Z (h C m)⟩

theorem outside_over (φ : R →+* K) [DecidableEq R] (e : Index) (L : ℕ) (h : Ones F) :
    accepts (F.map (castUnit R)) [(e,1)] = false ↔ outsideSpan K L e F := by
  rw [←Bool.not_eq_true,accepts_over φ ↥(range L),change_space φ _ h,readOver,readOver,
    map_one,add_zero,one_smul]
  rfl

theorem grid_ones (d : u.Nodup) : Ones (Phase.matrix L k r u) := by
  rintro C m ⟨c,t⟩ v
  obtain ⟨b,e,rfl⟩ := List.mem_map.mp m
  exact ((Phase.member d ((mem_box d).mp e).1).mp v).1

theorem row_ones : Ones (diagonal U k) := by
  rintro C m ⟨c,t⟩ v
  obtain ⟨b,e,rfl⟩ := List.mem_map.mp m
  exact (stripe_mem (sort_nodup _ _) e v).2.1

theorem keep_ones (P : Finset ℕ → Prop) [DecidablePred P] (h : Ones F) :
    Ones (F.map (keep P)) := by
  intro C m t v
  obtain ⟨B,z,rfl⟩ := List.mem_map.mp m
  exact h B z _ (List.mem_filter.mp v).1

end Erdos1189.Modular
