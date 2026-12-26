import Erdos1189.Unordered
/-! Combining independently priced alphabets and an unpriced terminal set. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Real 
variable {k n i m r p : ℕ} {u a b d : ℝ}

abbrev Shelf := Finset (Finset ℕ)

theorem weighted_image {C : Type} [Fintype C] (V : Shelf)
    (readout : C → Finset ℕ) (tax : C → ℝ)
    (q : ∀ A ∈ V, ∃ z, readout z = A ∧ tax z ≤ a)
    (t : ∑ z, exp (-tax z) ≤ exp b) : (V.card:ℝ) ≤ exp (b+a) := by
  choose f e g using fun A : V => q A.val A.property
  have i : Function.Injective f := fun x y h =>
    Subtype.ext ((e x).symm.trans ((congrArg readout h).trans (e y)))
  have u : ∑ _A : V, exp (-a) ≤ ∑ z, exp (-tax z) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun z => exp (-tax z))
      (subset_univ (univ.image f)) fun _ _ _ => (exp_pos _).le)
    rw [sum_image (Function.Injective.injOn i)]
    exact sum_le_sum fun A _ => exp_le_exp.mpr (neg_le_neg (g A))
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,exp_neg,←div_eq_mul_inv] at u
  rw [exp_add]
  exact (div_le_iff₀ (exp_pos _)).mp (u.trans t)

def Letter (U : ℕ → Shelf) (E : Shelf) (n : ℕ) :=
  ((i : ↥(range n)) → ↥(U i.val)) × ↥E

noncomputable instance (U : ℕ → Shelf) (E : Shelf) (n : ℕ) :
    Fintype (Letter U E n) := by unfold Letter; infer_instance

variable {U : ℕ → Shelf} {E : Shelf} {costs : ℕ → Finset ℕ → ℝ} {a₁ : ℕ → ℝ}

def readMail (z : Letter U E n) : Finset ℕ :=
  z.2.val ∪ univ.biUnion (fun i => (z.1 i).val)

def taxes (costs : ℕ → Finset ℕ → ℝ) (z : Letter U E n) :=
  ∑ i, costs i.val (z.1 i).val

theorem available_letter {A : Finset ℕ} (R : ℕ → Finset ℕ) {Z : Finset ℕ}
    (m : Z ∈ E) (u : ∀ i < n, R i ∈ U i) (e : A = Z ∪ (range n).biUnion R)
    (h : ∑ i ∈ range n, costs i (R i) ≤ a) :
    ∃ z : Letter U E n, readMail z = A ∧ taxes costs z ≤ a := by
  refine ⟨⟨fun i => ⟨R i.val,u _ (mem_range.mp i.property)⟩,⟨Z,m⟩⟩,?_,?_⟩
  · rw [e]
    unfold readMail
    change Z ∪ univ.biUnion (fun i : ↥(range n) => R i.val) = _
    ext x
    simp
  · exact (sum_coe_sort (range n) (fun i => costs i (R i))).le.trans h

theorem mail_budget (l : (E.card:ℝ) ≤ exp b)
    (q : ∀ i < n, ∑ z ∈ U i, exp (-costs i z) ≤ exp (a₁ i)) :
    ∑ z : Letter U E n, exp (-taxes costs z) ≤ exp ((∑ i ∈ range n, a₁ i) + b) := by
  let f (i : ↥(range n)) (z : ↥(U i.val)) := exp (-costs i.val z.val)
  have s : ∏ i : ↥(range n), ∑ z, f i z ≤ exp (∑ i ∈ range n, a₁ i) := by
    rw [Real.exp_sum,←prod_coe_sort (range n) (fun i => exp (a₁ i))]
    unfold f
    refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) ?_
    intro i _
    exact (sum_coe_sort (U i.val) (fun z => exp (-costs i.val z))).le.trans
      (q _ (mem_range.mp i.property))
  rw [Fintype.prod_sum] at s
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul s l (Nat.cast_nonneg _) (exp_pos _).le)
  unfold Letter
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_le_sum fun z _ => ?_
  simp only [taxes,←sum_neg_distrib,Real.exp_sum,sum_const,card_univ,Fintype.card_coe,
    nsmul_eq_mul,f]
  exact (mul_comm _ _).le


def Uses (U : ℕ → Shelf) (E : Shelf) (n : ℕ) (costs : ℕ → Finset ℕ → ℝ)
    (a : ℝ) (A : Finset ℕ) :=
  ∃ (R : ℕ → Finset ℕ) (Z : Finset ℕ), Z ∈ E ∧ (∀ i < n, R i ∈ U i) ∧
    A = Z ∪ (range n).biUnion R ∧ ∑ i ∈ range n, costs i (R i) ≤ a

theorem count_letters {V : Shelf} (l : (E.card:ℝ) ≤ exp b)
    (q : ∀ i < n, ∑ z ∈ U i, exp (-costs i z) ≤ exp (a₁ i))
    (y : ∀ A ∈ V, Uses U E n costs a A) :
    (V.card:ℝ) ≤ exp ((∑ i ∈ range n, a₁ i) + b + a) := by
  refine weighted_image V readMail (taxes costs) ?_ (mail_budget l q)
  intro A h
  obtain ⟨R,Z,m,t,e,u⟩ := y _ h
  exact available_letter R m t e u

theorem terminal_choices {V : Finset ℕ} (h : (V.card:ℝ) ≤ exp a) (n : ℕ) :
    ((V.powersetCard n).card:ℝ) ≤ exp (n*a) := by
  have g : ∑ _i ∈ V, exp (-(0:ℝ)) ≤ exp a := by simpa
  have w := (discounted V (fun _ => 0) g n).trans
    (exp_le_exp.mpr (sub_le_self _ (logFac_pos n)))
  simpa using w

end
end Erdos1189.Refined
