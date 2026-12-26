import Erdos1189.HankelCut
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}
    {c : ℕ → α → ℕ} {x : ℕ}

/-! Each alphabet has at most x letters and only one free letter.
The small-word count depends on the active degree even when there
are many inactive sites. -/

def cheap (d : ℕ → Finset α) (c : ℕ → α → ℕ) (u : List ℕ) (x : ℕ) :=
  ∀ i ∈ u, (d i).card ≤ x ∧ ∃ t : ↥(d i), ∀ s : ↥(d i), s ≠ t → 0 < c i s

theorem tallied {V : Type} [Fintype V] (f : V → Prop) [DecidablePred f] :
    (univ.filter f).card = ∑ v, if f v then 1 else 0 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]

theorem count_one (d : ℕ → Finset α) (c : ℕ → α → ℕ) (i n : ℕ) (u : List ℕ) :
    smallCount d c (i::u) n = ∑ t : ↥(d i), ∑ b : Letters d u,
      if c i t + load d c u b ≤ n then 1 else 0 := by
  simp only [smallCount,Light,Fintype.card_subtype]; rw [tallied]
  exact Fintype.sum_prod_type
    (fun p : ↥(d i) × Letters d u => if c i p.1 + load d c u p.2 ≤ n then 1 else (0 : ℕ))

theorem growing (h : cheap d c (i::u) x) (n : ℕ) :
    smallCount d c (i::u) n ≤ smallCount d c u n +
    x * (if n = 0 then 0 else smallCount d c u (n-1)) := by
  obtain ⟨l,t,q⟩ := h i List.mem_cons_self
  have w (a : ↥(d i)) (m : ℕ) (f : ∀ b : ℕ, c i a + b ≤ n → b ≤ m) :
      (∑ b : Letters d u, if c i a + load d c u b ≤ n then 1 else (0:ℕ))
        ≤ smallCount d c u m := by
    simp only [smallCount,Light,Fintype.card_subtype]; rw [tallied]
    apply sum_le_sum
    intro b _
    by_cases z : c i a + load d c u b ≤ n
    · simp [z,f _ z]
    simp [z]
  let r := if n = 0 then 0 else smallCount d c u (n-1)
  rw [count_one]
  apply le_trans (b:=∑ a : ↥(d i), ((if a=t then smallCount d c u n else 0)+r))
  · apply sum_le_sum
    intro a _
    by_cases z : a=t
    · rw [ite_eq_left z]
      exact (w a n (by intros; omega)).trans (Nat.le_add_right ..)
    rw [ite_eq_right z,zero_add]
    have g := q a z
    by_cases e : n = 0
    · have v (b : Letters d u) : ¬ c i a + load d c u b ≤ n := by omega
      simp [v]
    simp only [r,ite_eq_right e]
    exact w a _ (by intros; omega)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    smul_eq_mul,Fintype.card_coe]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right r l) _

theorem count (h : cheap d c u x) (y : 1 ≤ x) (n : ℕ) :
    smallCount d c u n ≤ 2^u.length * x^n := by
  induction u generalizing n with
  | nil =>
    apply (Fintype.card_subtype_le _).trans
    rw [size]
    simpa [volume] using Nat.one_le_pow n x y
  | cons i u ih =>
    have j : cheap d c u x := fun a m => h a (List.mem_cons_of_mem _ m)
    apply (growing h n).trans
    rw [List.length_cons,pow_succ,mul_right_comm,Nat.mul_two]
    refine Nat.add_le_add (ih j _) ?_
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,pow_succ]
      rw [mul_comm x,←mul_assoc]
      exact Nat.mul_le_mul_right x (ih j n)

theorem few (h : cheap d c u x) (n : ℕ) :
    smallCount d c u n ≤ (1+u.length*x)^n := by
  induction u generalizing n with
  | nil =>
    apply (Fintype.card_subtype_le _).trans
    simp [size,volume]
  | cons i u ih =>
    have j : cheap d c u x := fun a m => h a (List.mem_cons_of_mem _ m)
    apply (growing h n).trans
    rw [List.length_cons,add_mul,one_mul,←add_assoc]
    cases n with
    | zero => simpa using ih j 0
    | succ n =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      apply (Nat.add_le_add (ih j (n+1)) (Nat.mul_le_mul_left x (ih j n))).trans
      rw [pow_succ',←add_mul,pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right ..) n)

end
end Erdos1189.Hankel
