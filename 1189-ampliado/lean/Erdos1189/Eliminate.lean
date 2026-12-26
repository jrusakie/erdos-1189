import Erdos1189.PackedColumn
/-! Gaussian column elimination, also testing membership after any field extension. -/
namespace Erdos1189.Span
open Finset
variable {Z R K : Type} [Field R] [Field K] [DecidableEq R] {n : ℕ}
variable {P Q : Raw R} {F : List (Raw R)}

def reduceCol : ℕ → List (Raw R) → Raw R → Bool
  | 0,_,_ => false
  | _+1,[],x => (locate x).isNone
  | n+1,p::F,x => reduceCol n (F.map (cancel p)) (cancel p x)

def accepts (F : List (Raw R)) (P : Raw R) := reduceCol (F.length+1) F P

variable (φ : R →+* K)

noncomputable def spaceOver (Z : Type) (F : List (Raw R)) : Submodule K (Chain K Z) :=
  Submodule.span K {x | ∃ P ∈ F, readOver φ Z P = x}

noncomputable def residual (P : Raw R) (x : Chain K Z) :=
  x - (x (indexOf P,[]) / φ (amount (indexOf P) P)) • readOver φ Z P

theorem residual_parse (Z : Type) (P Q : Raw R) :
    residual φ P (readOver φ Z Q) = readOver φ Z (cancel P Q) := by
  simp only [residual,at_key,cancel,read_deduct,map_div₀]

theorem residual_base (Z : Type) (P : Raw R) : residual φ P (readOver φ Z P) = 0 := by
  unfold residual
  by_cases h : readOver φ Z P = 0
  · simp [h]
  rw [at_key,div_self ((map_ne_zero φ).mpr (index_nonzero φ h)),one_smul,sub_self]

theorem residual_add (P : Raw R) (x y : Chain K Z) :
    residual φ P (x+y) = residual φ P x + residual φ P y := by
  rw [residual,residual,residual,Finsupp.add_apply,add_div,add_smul,sub_add_sub_comm]

theorem residual_scale (P : Raw R) (x : Chain K Z) (t : K) :
    residual φ P (t • x) = t • residual φ P x := by
  rw [residual,residual,Finsupp.smul_apply,smul_eq_mul,mul_div_assoc,mul_smul,smul_sub]


omit [DecidableEq R] in
theorem mem_over (Z : Type) (m : P ∈ F) : readOver φ Z P ∈ spaceOver φ Z F :=
  Submodule.subset_span ⟨_,m,rfl⟩

theorem space_reduce (Z : Type) (P Q : Raw R) (F : List (Raw R)) :
    readOver φ Z Q ∈ spaceOver φ Z (P::F) ↔ readOver φ Z (cancel P Q) ∈ spaceOver φ Z (F.map (cancel P)) := by
  rw [←residual_parse]
  constructor
  · generalize readOver φ Z Q = y
    intro h
    unfold spaceOver at h
    induction h using Submodule.span_induction with
    | mem x e =>
      obtain ⟨C,m,rfl⟩ := e
      rcases List.mem_cons.mp m with rfl|u
      · rw [residual_base]; exact Submodule.zero_mem _
      rw [residual_parse]
      exact mem_over φ Z (List.mem_map.mpr ⟨C,u,rfl⟩)
    | zero => simp [residual]
    | add x y _ _ p q => rw [residual_add]; exact Submodule.add_mem _ p q
    | smul t x _ h => rw [residual_scale]; exact Submodule.smul_mem _ t h
  · intro h
    have v := mem_over φ Z (show P ∈ P::F from List.mem_cons_self)
    have w : spaceOver φ Z (F.map (cancel P)) ≤ spaceOver φ Z (P::F) := by
      apply Submodule.span_le.mpr
      rintro x ⟨C,m,rfl⟩
      obtain ⟨D,d,rfl⟩ := List.mem_map.mp m
      rw [←residual_parse,residual]
      exact Submodule.sub_mem _ (mem_over φ Z (List.mem_cons_of_mem _ d))
        (Submodule.smul_mem _ _ v)
    have z := w h
    rw [residual] at z
    rwa [←sub_add_cancel (readOver φ Z Q)
      ((readOver φ Z Q (indexOf P,[]) / φ (amount (indexOf P) P)) • readOver φ Z P),
      Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ v)]

theorem reduceCol_iff (Z : Type) (h : F.length < n) :
    reduceCol n F P = true ↔ readOver φ Z P ∈ spaceOver φ Z F := by
  induction n generalizing P F with
  | zero => omega
  | succ n ih =>
    cases F with
    | nil =>
      simp [reduceCol,spaceOver,locate_none φ Z]
    | cons Q F =>
      rw [reduceCol,space_reduce φ Z Q P F]
      exact ih (by simp only [List.length_map]; simpa using h)

theorem accepts_over (Z : Type) :
    accepts F P = true ↔ readOver φ Z P ∈ spaceOver φ Z F :=
  reduceCol_iff φ Z (Nat.lt_succ_self _)

variable (K : Type) [Field K] {P : Col} {F : List Col}

noncomputable def space (Z : Type) (F : List Col) : Submodule K (Chain K Z) :=
  Submodule.span K {x | ∃ P ∈ F, parse K Z P = x}

theorem space_mem (Z : Type) (m : P ∈ F) : parse K Z P ∈ space K Z F :=
  Submodule.subset_span ⟨_,m,rfl⟩

theorem rational_space [CharZero K] (Z : Type) (F : List Col) :
    space K Z F = spaceOver (Rat.castHom K) Z F := by
  simp only [space,spaceOver,parse_cast]

theorem accepts_iff [CharZero K] (Z : Type) :
    accepts F P = true ↔ parse K Z P ∈ space K Z F := by
  rw [accepts_over (Rat.castHom K) Z,parse_cast,rational_space]

end Erdos1189.Span
