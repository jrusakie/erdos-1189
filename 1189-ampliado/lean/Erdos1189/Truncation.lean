import Erdos1189.Monomial
/-! Multiplication by a monomial and by a single affine row. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}

def step (i m : ℕ) : Index := Finsupp.single i m

@[simp] theorem step_at (i m : ℕ) : step i m i = m := Finsupp.single_eq_same

theorem step_off (v : i ≠ j) : step i m j = 0 := by simp [step,v]

theorem step_support (p : 0 < m) : (step i m).support = {i} :=
  Finsupp.support_single _ p.ne'

theorem plus_support (b c : Index) : (b+c).support = b.support ∪ c.support :=
  Finsupp.support_add_eq_union

def bump (k : ℕ) (c : Index) : Chain K Z →ₗ[K] Chain K Z :=
  extend fun b l => if (b+c).support.card ≤ k then cell (b+c) l else 0

theorem bump_cell (k : ℕ) (b c : Index) (l : List Z) :
    bump k c (cell (K:=K) b l) = if (b+c).support.card ≤ k then cell (b+c) l else 0 :=
  extend_cell _

theorem bump_add (c b : Index) (x : Chain K Z) :
    bump k c (bump k b x) = bump k (b+c) x := by
  induction x using build with
  | h0 => simp
  | add x y h g => simp only [map_add,h,g]
  | mul a f l =>
    rw [map_smul,map_smul,map_smul,bump_cell]
    split
    · simp only [bump_cell,add_assoc]
    next e =>
      have t : ¬(f+(b+c)).support.card ≤ k :=
        fun q => e ((card_le_card (by rw [←add_assoc,plus_support (f+b)]; exact subset_union_left)).trans q)
      rw [bump_cell,ite_eq_right t,map_zero]

theorem bumps (c b : Index) (x : Chain K Z) :
    bump k c (bump k b x) = bump k b (bump k c x) := by
  rw [bump_add,bump_add,add_comm c b]

def factor (k i : ℕ) (a : K) : Chain K Z →ₗ[K] Chain K Z :=
  bump k (step i 1) - a • LinearMap.id

theorem factor_apply (x : Chain K Z) (t : K) :
    factor k i t x = bump k (step i 1) x - t • x := rfl

theorem bump_factor (c : Index) (x : Chain K Z) (t : K) :
    bump k c (factor k i t x) = factor k i t (bump k c x) := by
  rw [factor_apply,factor_apply,map_sub,map_smul,bumps]

theorem factors (x : Chain K Z) (t s : K) :
    factor k i t (factor k j s x) = factor k j s (factor k i t x) := by
  rw [factor_apply,factor_apply (i:=i),map_sub,map_smul,bump_factor]

def product (a : Z → ℕ → K) (k : ℕ) (z : Z) :
    List ℕ → (Chain K Z →ₗ[K] Chain K Z)
  | [] => LinearMap.id
  | i::u => (factor k i (a z i)).comp (product a k z u)

@[simp] theorem product_nil (x : Chain K Z) : product a k z [] x = x := rfl

theorem product_cons (x : Chain K Z) : product a k z (i::u) x =
    factor k i (a z i) (product a k z u x) := rfl

theorem bump_product (x : Chain K Z) :
    bump k c (product a k z u x) = product a k z u (bump k c x) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [product_cons,product_cons,bump_factor,ih]

theorem factor_product (x : Chain K Z) (t : K) :
    factor k i t (product a k z u x) = product a k z u (factor k i t x) := by
  rw [factor_apply,factor_apply (i:=i),map_sub,map_smul,bump_product]

theorem product_perm (p : u.Perm v) (x : Chain K Z) :
    product a k z u x = product a k z v x := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [product_cons,product_cons,ih]
  | swap => simp only [product_cons]; exact factors _ _ _
  | trans _ _ f g => exact f.trans g

end
end Erdos1189.Span
