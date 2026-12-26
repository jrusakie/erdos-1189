import Erdos1189.DigitStates

namespace Erdos1189.Transport.Digits
open Finset Grid
variable {V S T U : Mask} {k d t : ℕ} {R Q : Needs} {n a b : Counts}

noncomputable section
open scoped Classical

def digitsAround (V : Mask) (t : ℕ) (n : Counts) : Finset Counts :=
  (V.pi (fun _ => range 2)).image fun w i =>
    if h : i ∈ V then down t (n i) - w i h else down t (n i)
def chargesAround (V : Mask) (t : ℕ) (Q : Needs) :=
  (Q.pi (fun _ => range (V.card+1))).image fun w =>
    Q.image fun q => (q.1, if m : q ∈ Q then up t q.2 - w q m else 0)

def numbersAround (V : Mask) (t : ℕ) (k : ℕ) :=
  (range (V.card+1)).image fun i => down t k - i

def layer (V : Mask) (z : Node) (t : ℕ) : Finset Node :=
  digitsAround V t z.1 ×ˢ (chargesAround V t z.2.1 ×ˢ
    (chargesAround V t z.2.2.1 ×ˢ numbersAround V t z.2.2.2))

theorem digits_mem (h : ∀ i, a i ≤ down t (n i) ∧ down t (n i) ≤ a i + bit V i) :
    a ∈ digitsAround V t n := by
  refine mem_image.mpr ⟨(fun i _ => down t (n i) - a i),mem_pi.mpr ?_,?_⟩
  · intro i m
    have := h i
    simp only [bit,ite_true,m] at this
    apply mem_range.mpr
    omega
  · funext i
    have w := h i
    by_cases v : i ∈ V <;> simp only [v,bit,ite_true,ite_false,dite_true,dite_false] at w ⊢
    all_goals omega

theorem charges_mem (h : nearQ V t Q R) : R ∈ chargesAround V t Q := by
  obtain ⟨f,h,rfl⟩ := h
  refine mem_image.mpr ⟨(fun q _ => up t q.2 - f q),mem_pi.mpr ?_,?_⟩
  · intro q m
    have := h q m
    apply mem_range.mpr
    omega
  · apply image_congr
    intro q m
    change q ∈ Q at m
    have := h q m
    simp only [dite_eq_left m,Prod.mk.injEq,true_and]
    omega

theorem Reached.mem {z y : Node} (r : Reached V z t y) : y ∈ layer V z t := by
  obtain ⟨c,q,r,a,b⟩ := r.bounds
  simp only [layer,mem_product]
  exact ⟨digits_mem c,charges_mem q,charges_mem r,mem_image.mpr
    ⟨down t z.2.2.2-y.2.2.2,mem_range.mpr (by omega),by omega⟩⟩

theorem digit_bound (V : Mask) (z : Node) (t : ℕ) :
    (layer V z t).card ≤
    2^V.card * (V.card+1)^(z.2.1.card + z.2.2.1.card + 1) := by
  have n : (digitsAround V t z.1).card ≤ 2^V.card :=
    card_image_le.trans (by simp [card_pi])
  have q (Q : Needs) : (chargesAround V t Q).card ≤ (V.card+1)^Q.card :=
    card_image_le.trans (by simp [card_pi])
  have k : (numbersAround V t z.2.2.2).card ≤ V.card+1 :=
    card_image_le.trans (card_range _).le
  simp only [layer,card_product,pow_succ,pow_add,mul_assoc]
  exact Nat.mul_le_mul n (Nat.mul_le_mul (q _) (Nat.mul_le_mul (q _) k))

end

theorem options_bound (V : Mask) :
    (V.powerset ×ˢ V.powerset).card = 4^V.card := by
  rw [card_product,card_powerset,←mul_pow]
  rfl
end Erdos1189.Transport.Digits
