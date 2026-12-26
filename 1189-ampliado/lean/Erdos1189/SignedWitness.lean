import Erdos1189.PriceBills
/-! An obstruction at any depth. The vector equality compares separately
every nonempty allowed weighted subset of integral sum. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Erdos1189.Phase Erdos1189.Row
variable {P : Finset ℕ → Prop} [DecidablePred P]


def Nets (L k : ℕ) (U : Finset ℕ) (P : Finset ℕ → Prop) [DecidablePred P]
    (w : Alphabet U r →₀ ℚ) : Prop :=
  (∑ a ∈ w.support, w a) = 1 ∧
  (∑ a ∈ w.support, w a • subtotal L k U P a.val) = 0

def Signed (L k r : ℕ) (U : Finset ℕ) (P : Finset ℕ → Prop) [DecidablePred P] :=
  ∃ w : Alphabet U r →₀ ℚ, Nets L k U P w

def atZero := read (fun b => if b = 0 then 1 else 0)

theorem at_origin : atZero (cell 0 []) = 1 := by
  change listen atZero 0 = 1
  simp [atZero,read_all]

theorem paid_zero (P : Finset ℕ → Prop) [DecidablePred P] (h : ∀ i ∈ U, 0 < a i) :
    atZero (subtotal L k U P a) = 0 := by
  rw [subtotal,map_sum]
  apply sum_eq_zero
  intro T g
  change listen atZero (trace a T) = 0
  rw [atZero,read_all,ite_eq_right (nonzero_trace h (mem_filter.mp g).1)]

theorem balances (P : Finset ℕ → Prop) [DecidablePred P] (w : Alphabet U r →₀ ℚ) :
    charges L k r U P w = cell 0 [] ↔ Nets L k U P w := by
  rw [charges,Finsupp.linearCombination_apply,Finsupp.sum,Nets]
  simp only [bill,smul_sub,sum_sub_distrib,←sum_smul]
  constructor
  · intro h
    have t := congrArg (fun x => atZero x) h
    have z : atZero (∑ a ∈ w.support, w a • subtotal L k U P a.val) = 0 := by
      rw [map_sum]
      apply sum_eq_zero
      intro a _
      rw [map_smul,paid_zero P (alphabet_pos a),smul_zero]
    rw [map_sub,map_smul,at_origin,z,sub_zero,smul_eq_mul,mul_one] at t
    rw [t,one_smul,sub_eq_self] at h
    exact ⟨t,h⟩
  rintro ⟨s,t⟩
  rw [s,t,one_smul,sub_zero]

theorem no_pricing (P : Finset ℕ → Prop) [DecidablePred P] :
    Signed L k r U P ↔ ¬ ∃ p, identity L k r U (prune P p) := by
  rw [←ticket,not_not,LinearMap.mem_range,Signed]
  exact exists_congr fun w => (balances P w).symm

theorem deadline (p : P ∅) :
    Signed (period U) k r U P ↔ screen P (table U k r) = false := by
  have t := price_rule (L:=period U) (k:=k) (r:=r) P (sort_nodup U (· ≤ ·))
  rw [sort_toFinset,and_iff_right p] at t
  rw [no_pricing,←t,table,Bool.not_eq_true]

theorem denies (v : ∀ i ∈ U, 1 < i) (d : Down P)
    (w : Signed (period U) k r U P) :
    ¬ ∃ S ⊆ U, S.card ≤ k ∧ P S ∧ IsCoveringSet S := by
  rintro ⟨S,h,t,a,y⟩
  have j := screen_complete v d ⟨S,h,t,a,y⟩ r
  exact Bool.false_ne_true (((deadline (d _ _ (empty_subset _) a)).mp w).symm.trans j)

theorem exhaustive (v : ∀ i ∈ U, 1 < i) (d : Down P) (p : P ∅) :
    Signed (period U) k (k+1) U P ↔ ¬ ∃ S ⊆ U, S.card ≤ k ∧ P S ∧ IsCoveringSet S := by
  rw [deadline p,←Bool.not_eq_true,screen_iff v d]

end
end Erdos1189.Pattern
