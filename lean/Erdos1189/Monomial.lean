import Erdos1189.Simpson
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
/-! A free module of polynomial chains, with support truncated by the row budget. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical

abbrev Index := ℕ →₀ ℕ
abbrev Chain (K Z : Type) [Zero K] := (Index × List Z) →₀ K

variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}

def cell (b : Index) (l : List Z) : Chain K Z := Finsupp.single (b,l) 1

def extend (g : Index → List Z → Chain K Z) : Chain K Z →ₗ[K] Chain K Z :=
  Finsupp.linearCombination K (fun t => g t.1 t.2)

@[simp] theorem extend_cell (g : Index → List Z → Chain K Z) :
    extend g (cell b l) = g b l := by
  simp [extend,cell]

theorem build (P : Chain K Z → Prop) (h0 : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ a : K, ∀ b l, P (a • cell b l)) (x : Chain K Z) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact h0
  | add x y h g => exact add x y h g
  | single t a =>
    rcases t with ⟨b,l⟩
    simpa [cell,Finsupp.smul_single] using mul a b l

def within (P : Index → Prop) (x : Chain K Z) := ∀ t ∈ x.support, P t.1

theorem within.zero (P : Index → Prop) : within P (0 : Chain K Z) := by
  simp [within]

theorem within.plus {P : Index → Prop} (p : within P x) (q : within P y) :
    within P (x+y) := by
  intro t h
  exact (mem_union.mp (Finsupp.support_add h)).elim (p t) (q t)

theorem within.smul {P : Index → Prop} (f : within P x) (a : K) :
    within P (a • x) := fun t h => f t (Finsupp.support_smul h)

theorem within.minus {P : Index → Prop} (p : within P x) (q : within P y) :
    within P (x-y) := by
  simpa [sub_eq_add_neg] using p.plus (q.smul (-1))

theorem within.atom {P : Index → Prop} (p : P b) (l : List Z) :
    within P (cell (K:=K) b l) := by
  simpa [within,cell] using p

theorem within.weak {P Q : Index → Prop} (p : within P x) (f : ∀ b, P b → Q b) :
    within Q x := fun t h => f _ (p t h)

theorem within.both {P Q : Index → Prop} (p : within P x) (q : within Q x) :
    within (fun b => P b ∧ Q b) x := fun t h => ⟨p t h,q t h⟩

theorem under {P : Index → Prop} (s : within P x) (Q : Chain K Z → Prop)
    (h0 : Q 0) (plus : ∀ x y, Q x → Q y → Q (x+y))
    (mul : ∀ (a : K) b l, P b → Q (a • cell b l)) : Q x := by
  rw [← Finsupp.sum_single x]
  apply Finset.sum_induction
  · exact plus
  · exact h0
  · rintro ⟨b,l⟩ h
    simpa [cell,Finsupp.smul_single] using mul (x (b,l)) b l (s _ h)

end
end Erdos1189.Span
