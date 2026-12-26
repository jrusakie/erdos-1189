import Erdos1189.Truncation
/-! Alternating deletion on lists of challenges, with repetitions allowed. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}

def tag (z : Z) : Chain K Z →ₗ[K] Chain K Z := extend fun b l => cell b (z::l)

@[simp] theorem tag_cell : tag z (cell (K:=K) b l) = cell b (z::l) := extend_cell _

theorem bump_tag (x : Chain K Z) :
    bump k b (tag z x) = tag z (bump k b x) := by
  induction x using build with
  | h0 => simp
  | add x y h g => simp only [map_add,h,g]
  | mul t c l => simp only [map_smul,tag_cell,bump_cell]; split <;> simp

def deleteTerm (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) (b : Index) :
    List Z → Chain K Z
  | [] => 0
  | z::l => product a k z u (cell (K:=K) b l) - tag z (deleteTerm a k u b l)

def delta (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) : Chain K Z →ₗ[K] Chain K Z :=
  extend (deleteTerm a k u)

@[simp] theorem delta_empty : delta a k u (cell b []) = 0 := by
  rw [delta,extend_cell,deleteTerm]

theorem delta_tag (x : Chain K Z) :
    delta a k u (tag z x) = product a k z u x - tag z (delta a k u x) := by
  induction x using build with
  | h0 => simp
  | add x y h g => simp only [map_add,h,g]; rw [sub_add_sub_comm]
  | mul t c l =>
    simp only [map_smul,tag_cell,delta,extend_cell,deleteTerm,smul_sub]

theorem delta_cons :
    delta a k u (cell b (z::l)) =
      product a k z u (cell (K:=K) b l) - tag z (delta a k u (cell (K:=K) b l)) := by
  rw [←tag_cell,delta_tag]

theorem delta_bump (x : Chain K Z) :
    delta a k u (bump k c x) = bump k c (delta a k u x) := by
  induction x using build with
  | h0 => simp
  | add x y h g => simp only [map_add,h,g]
  | mul t b l =>
    simp only [map_smul]
    congr 1
    induction l with
    | nil => rw [bump_cell,delta_empty,map_zero]; split <;> simp
    | cons z l ih =>
      rw [←tag_cell,bump_tag,delta_tag,delta_tag,map_sub,bump_tag,bump_product,ih]

theorem delta_factor (x : Chain K Z) (t : K) :
    delta a k u (factor k i t x) = factor k i t (delta a k u x) := by
  rw [factor_apply,factor_apply,map_sub,delta_bump,map_smul]

theorem delta_product (x : Chain K Z) :
    delta a k u (product a k z v x) = product a k z v (delta a k u x) := by
  induction v with
  | nil => rfl
  | cons i v ih => rw [product_cons,product_cons,delta_factor,ih]

theorem square_zero (x : Chain K Z) : delta a k u (delta a k u x) = 0 := by
  induction x using build with
  | h0 => simp
  | add x y h g => simp only [map_add,h,g,add_zero]
  | mul t b l =>
    have f : delta a k u (delta a k u (cell (K:=K) b l)) = 0 := by
      induction l with
      | nil => simp
      | cons z l ih =>
        rw [delta_cons,map_sub,delta_product,delta_tag,ih,map_zero,sub_zero,sub_self]
    rw [map_smul,map_smul,f,smul_zero]

theorem delta_perm (p : u.Perm v) (x : Chain K Z) :
    delta a k u x = delta a k v x := by
  induction x using build with
  | h0 => simp
  | add x y h g => simp only [map_add,h,g]
  | mul t b l =>
    simp only [map_smul]
    congr 1
    induction l with
    | nil => simp
    | cons z l ih => rw [delta_cons,delta_cons,product_perm p,ih]

end
end Erdos1189.Span
