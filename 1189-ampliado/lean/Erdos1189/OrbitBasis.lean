import Erdos1189.RootColumns
/-! Remove the period coordinate. This works at every multiplier degree. -/
namespace Erdos1189.Phase
open Finset Erdos1189.Span
variable {K : Type} [Field K] {Z : Type} {ξ : K} {u v : List ℕ} {S T U : Finset ℕ}
    {L k m i j n r d z : ℕ} {b c : Index} {l : List Z} {x y w : Chain K Z}

def balance (L : ℕ) (P : Col) := P.filter fun q => decide (L ∣ load L q.1)

theorem read_balance (K Z : Type) [Field K] (P : Col) :
    parse K Z (balance L P) = project L (parse K Z P) := by
  induction P with
  | nil => simp [balance,parse]
  | cons p P ih =>
    rcases p with ⟨b,t⟩
    rw [parse,map_add,map_smul,project_cell,←ih]
    by_cases v : L ∣ load L b <;> simp [balance,v,parse]

def matrix (L k r : ℕ) (u : List ℕ) : List Col :=
  (box k r u).map fun b => balance L (vertices k b u)

theorem unproject (p : 0 < L) (h : IsPrimitiveRoot ξ L) (f : u.Nodup) :
    space K (↥(range L)) (matrix L k r u) ≤
      Submodule.span K (columns (marks L ξ) k u r) := by
  apply Submodule.span_le.mpr
  rintro x ⟨P,m,rfl⟩
  obtain ⟨b,t,rfl⟩ := List.mem_map.mp m
  rw [read_balance,average h p]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro z a
  obtain ⟨c,_,e⟩ := rescale (h.ne_zero p.ne') ⟨z,a⟩ b k u
  rw [show rotate L ξ z (parse K ↥(range L) (vertices k b u)) = _ from e]
  have v := (mem_box f).mp t
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨b,v.1,v.2,⟨z,a⟩,rfl⟩)

theorem projected_mem (p : 0 < L) (h : IsPrimitiveRoot ξ L) (f : u.Nodup)
    {x : Chain K ↥(range L)} (v : x ∈ Submodule.span K (columns (marks L ξ) k u r)) :
    project L x ∈ space K ↥(range L) (matrix L k r u) := by
  induction v using Submodule.span_induction with
  | zero => simp
  | add x y _ _ f g => rw [map_add]; exact Submodule.add_mem _ f g
  | smul a x _ g => rw [map_smul]; exact Submodule.smul_mem _ _ g
  | mem x e =>
    obtain ⟨b,t,d,z,rfl⟩ := e
    have w := space_mem K ↥(range L) (F:=matrix L k r u)
      (List.mem_map.mpr ⟨b,(mem_box f).mpr ⟨t,d⟩,rfl⟩)
    obtain ⟨c,g,a⟩ := rescale (h.ne_zero p.ne') z b k u
    rw [read_balance,←projected (z:=z.val) h,a,map_smul] at w
    simpa only [inv_smul_smul₀ g] using Submodule.smul_mem _ c⁻¹ w

def rejects (L k r : ℕ) (u : List ℕ) := accepts (matrix L k r u) [(0,1)]

theorem rank_iff [CharZero K] (p : 0 < L) (h : IsPrimitiveRoot ξ L) (f : u.Nodup) :
    rejects L k r u = true ↔ certificate (marks L ξ) k u r := by
  rw [rejects,accepts_iff K ↥(range L),parse,parse,add_zero,Rat.cast_one,one_smul]
  refine ⟨fun g => unproject p h f g,fun g => ?_⟩
  simpa only [project_origin] using projected_mem p h f g
end Erdos1189.Phase
