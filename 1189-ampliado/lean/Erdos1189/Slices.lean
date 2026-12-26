import Erdos1189.TapeDepth
namespace Erdos1189.Compression
open Finset Matrix Erdos1189.Register Erdos1189.Span Erdos1189.Tape Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]
variable {e c b z : Index} {P : Collection} {w : Quote k} {A S T C : Mask}

/-! Universal half-support width bound. Choose a pivot in a given
active mask and guess a left word before the pivot and a right one
after it. All nontrivial coefficients are paid at that one step. -/

variable {I J : Type} [Fintype I] [Fintype J]
variable (i : ℕ) (g : I → ℕ → α) (h : J → ℕ → α) (f : I → α → J → K)

def cross (a : α) : I ⊕ J → I ⊕ J → K :=
  Sum.elim (fun t => Sum.elim (fun _ => 0) (f t a)) (fun _ _ => 0)

def hinge : Machine K α where
  state := I ⊕ J
  first := Sum.elim (fun _ => 1) (fun _ => 0)
  turn d a := if d = i then Matrix.of (cross f a)
    else Matrix.of (fun t y => if t = y ∧ a = Sum.elim g h t d then 1 else 0)
  last := Sum.elim (fun _ => 0) (fun _ => 1)

theorem hinge_size : width (hinge i g h f) = Fintype.card I + Fintype.card J :=
  Fintype.card_sum

theorem side (a : ℕ → α) (t : I ⊕ J) (m : i ∉ u) (v : List ℕ) :
    Register.read (hinge i g h f) a (u++v) t =
      if ∀ d ∈ u, a d = Sum.elim g h t d then Register.read (hinge i g h f) a v t else 0 := by
  induction u with
  | nil => simp
  | cons j u ih =>
    rw [List.mem_cons,not_or] at m
    obtain ⟨y,l⟩ := m
    rw [List.cons_append,Register.read]
    change (∑ z : I ⊕ J, (if j = i then Matrix.of (cross f (a j)) else
      Matrix.of (fun s r => if s = r ∧ a j = Sum.elim g h s j then (1:K) else 0)) t z *
      Register.read (hinge i g h f) a (u++v) z) = _
    rw [ite_eq_right (Ne.symm y),sum_eq_single t]
    · rw [ih l]
      by_cases d : a j = Sum.elim g h t j <;> simp [d]
    · intro z _ k
      simp [Ne.symm k]
    simp

theorem hinge_score (a : ℕ → α) (m : i ∉ u) (n : i ∉ v) :
    score (hinge i g h f) (u++i::v) a =
      ∑ t : I, ∑ z : J, if (∀ d ∈ u, a d = g t d) ∧ (∀ d ∈ v, a d = h z d)
        then f t (a i) z else 0 := by
  unfold score
  change (∑ j : I ⊕ J, Sum.elim (fun _ => (1:K)) (fun _ => 0) j *
    Register.read (hinge i g h f) a (u++i::v) j) = _
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inr,Sum.elim_inl,zero_mul,one_mul,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro t _
  rw [side i g h f a _ m]
  by_cases h₀ : ∀ d ∈ u, a d = g t d
  · have g₀ : ∀ d ∈ u, a d = Sum.elim g h (Sum.inl t) d := h₀
    rw [ite_eq_left g₀,Register.read]
    have w : (hinge i g h f).turn i (a i) = Matrix.of (cross f (a i)) := by simp [hinge]
    rw [w]
    change (∑ z : I ⊕ J, Matrix.of (cross f (a i)) (Sum.inl t) z *
      Register.read (hinge i g h f) a v z) = _
    rw [Fintype.sum_sum_type]
    simp only [of_apply,cross,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,zero_add]
    apply sum_congr rfl
    intro z _
    have p := side i g h f a (Sum.inr z) n []
    rw [List.append_nil,Register.read] at p
    rw [p]
    by_cases yy : ∀ d ∈ v, a d = h z d
    · have h₁ : ∀ d ∈ v, a d = Sum.elim g h (Sum.inr z) d := yy
      rw [ite_eq_left h₁]
      have h₂ : (∀ d ∈ u, a d = g t d) ∧ (∀ d ∈ v, a d = h z d) := ⟨h₀,yy⟩
      erw [ite_eq_left h₂]
      exact mul_one _
    have h₁ : ¬ ∀ d ∈ v, a d = Sum.elim g h (Sum.inr z) d := yy
    rw [ite_eq_right h₁,mul_zero,ite_eq_right (fun g => yy g.2)]
  · simp [h₀]

end
end Erdos1189.Compression
