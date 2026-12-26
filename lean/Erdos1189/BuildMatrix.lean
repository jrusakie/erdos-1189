import Erdos1189.ExponentBox
/-! Computable construction of the rational matrix. Each label occurs once per challenge. -/
namespace Erdos1189.Span
open Finset
variable {Z : Type} {a : Z → ℕ → ℚ} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {x y w : Chain ℚ Z}
variable {P Q L : Col} {F : List Col}

def shift (k i : ℕ) : Col → Col
  | [] => []
  | (b,t)::Q =>
    let c := put i 1 b
    if c.support.card ≤ k then (c,t)::shift k i Q else shift k i Q

theorem shift_parse (K : Type) [Field K] (Z : Type) (P : Col) :
    parse K Z (shift k i P) = bump k (step i 1) (parse K Z P) := by
  induction P with
  | nil => simp [shift,parse]
  | cons p P ih =>
    rcases p with ⟨b,t⟩
    rw [shift,parse,map_add,map_smul,bump_cell]
    simp only [put_eq]
    split <;> simp only [parse,ih,smul_zero,zero_add]

def times (k i : ℕ) (t : ℚ) (P : Col) := deduct (shift k i P) t P

theorem times_parse (K : Type) [Field K] [CharZero K] (Z : Type) (P : Col) (t : ℚ) :
    parse K Z (times k i t P) = factor k i (t : K) (parse K Z P) := by
  rw [times,parse_deduct,shift_parse,factor_apply]

def column (k : ℕ) (g : ℕ → ℚ) (b : Index) : List ℕ → Col
  | [] => [(b,1)]
  | i::u => times k i (g i) (column k g b u)

theorem base_column (K : Type) [Field K] [CharZero K] (a : Z → ℕ → ℚ) (z : Z) (b : Index) :
    parse K Z (column k (a z) b u) = product (fun z d => (a z d : K)) k z u (cell b []) := by
  induction u with
  | nil => simp [column,parse]
  | cons i u ih => rw [column,product_cons,times_parse,ih]

theorem column_eq (a : Z → ℕ → ℚ) (z : Z) (b : Index) :
    parse ℚ Z (column k (a z) b u) = product a k z u (cell b []) := by
  simpa only [Rat.cast_id] using base_column (k:=k) (u:=u) ℚ a z b

def matrix (A : List Z) (a : Z → ℕ → ℚ) (k r : ℕ) (u : List ℕ) : List Col :=
  A.flatMap fun z => (box k r u).map fun b => column k (a z) b u

theorem space_eq {A : List Z} (w : ∀ z, z ∈ A) (f : u.Nodup) :
    space ℚ Z (matrix A a k r u) = Submodule.span ℚ (columns a k u r) := by
  unfold space
  congr 1
  ext x
  constructor
  · rintro ⟨P,m,rfl⟩
    obtain ⟨z,_,e⟩ := List.mem_flatMap.mp m
    obtain ⟨b,v,rfl⟩ := List.mem_map.mp e
    exact ⟨b,((mem_box f).mp v).1,((mem_box f).mp v).2,z,(column_eq ..).symm⟩
  · rintro ⟨b,v,h,z,rfl⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨z,w z,List.mem_map.mpr
      ⟨b,(mem_box f).mpr ⟨v,h⟩,rfl⟩⟩,column_eq ..⟩

def rejects (A : List Z) (a : Z → ℕ → ℚ) (k r : ℕ) (u : List ℕ) :=
  accepts (matrix A a k r u) [(0,1)]

theorem rejects_iff {A : List Z} (w : ∀ z, z ∈ A) (f : u.Nodup) :
    rejects A a k r u = true ↔ certificate a k u r := by
  rw [rejects,accepts_iff ℚ Z,space_eq w f,parse,parse,add_zero,Rat.cast_one,one_smul]
  rfl

end Erdos1189.Span
