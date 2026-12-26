import Erdos1189.WeighedSet
/-! Weights of an integer subtotal may use only the entries present in that subtotal. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Erdos1189.Phase

def groups (L k : ℕ) (U : Finset ℕ) (a : ℕ → ℕ) :=
  (U.powerset.erase ∅).filter fun T => T.card ≤ k ∧ L ∣ ∑ i ∈ T, a i * (L/i)

theorem mem_groups :
    T ∈ groups L k U a ↔ T ≠ ∅ ∧ T ⊆ U ∧ T.card ≤ k ∧ L ∣ ∑ i ∈ T, a i * (L/i) := by
  rw [groups,mem_filter,mem_erase,mem_powerset,and_assoc]

def score (L k : ℕ) (U : Finset ℕ) (p : Index → ℚ) (a : ℕ → ℕ) :=
  ∑ T ∈ groups L k U a, p (trace a T)

def identity (L k r : ℕ) (U : Finset ℕ) (p : Index → ℚ) :=
  ∀ a : ℕ → ℕ, (∀ i ∈ U, 0 < a i ∧ a i ≤ r+1) → score L k U p a = 1

def price (f : Index → ℚ) (b : Index) := -(sign b * f b)

theorem sum_gap (d : u.Nodup) (h : ∀ i ∈ u.toFinset, 0 < a i) :
    far (trim L k f) a u 0 = f 0 - score L k u.toFinset (price f) a := by
  rw [far_sum d,← add_sum_erase _ _ (show ∅ ∈ u.toFinset.powerset from
    mem_powerset.mpr (empty_subset _))]
  have e : trace a ∅ = 0 := by simp [trace]
  rw [prod_empty,one_mul,e,zero_add]
  have z : trim L k f 0 = f 0 := by simp [trim,load_zero]
  rw [z,score,groups,sub_eq_add_neg,←sum_neg_distrib]
  congr 1
  simp only [price,neg_neg]
  rw [sum_filter]
  apply sum_congr rfl
  intro T m
  have y := fun i v => h i (mem_powerset.mp (mem_erase.mp m).2 v)
  rw [sign_trace y,zero_add,trim,trace_support y,trace_load,mul_ite_zero]

theorem twist (p : Index → ℚ) :
    ∃ f : Index → ℚ, f 0 = 1 ∧ ∀ b, b ≠ 0 → price f b = p b := by
  refine ⟨fun b => if b = 0 then 1 else -(sign b * p b),by simp,fun b e => ?_⟩
  rw [price,ite_eq_right e,mul_neg,neg_neg,←mul_assoc,sign_sq,one_mul]

theorem simple_rule (d : u.Nodup) :
    Phase.rejects L k r u = false ↔ ∃ p, identity L k r u.toFinset p := by
  rw [dual_iff d]
  constructor
  · rintro ⟨f,e,v⟩
    refine ⟨price f,fun a h => ?_⟩
    have g := v a (fun i m => h i (List.mem_toFinset.mpr m))
    rw [sum_gap d (fun i m => (h i m).1),e,sub_eq_zero] at g
    exact g.symm
  · rintro ⟨p,h⟩
    obtain ⟨f,e,v⟩ := twist p
    refine ⟨f,e,fun a w => ?_⟩
    have n : ∀ i ∈ u.toFinset, 0 < a i ∧ a i ≤ r+1 :=
      fun i m => w i (List.mem_toFinset.mp m)
    rw [sum_gap d (fun i m => (n i m).1),sub_eq_zero,e,←h a n,score,score]
    apply sum_congr rfl
    intro T m
    have g := (mem_groups.mp m)
    symm
    apply v
    intro t
    have y := trace_support (T:=T) (fun i q => (n i (g.2.1 q)).1)
    rw [t,Finsupp.support_zero] at y
    exact g.1 y.symm
end
end Erdos1189.Pattern
