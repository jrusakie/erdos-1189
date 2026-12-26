import Erdos1189.LocalDifferences
/-! Change the baseline weights only on a permitted set of at most k labels. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Erdos1189.Phase Erdos1189.Row
variable {P : Finset ℕ → Prop} [DecidablePred P]


abbrev Thin (U : Finset ℕ) (k r : ℕ) (P : Finset ℕ → Prop) :=
  {a : Alphabet U r // ∃ S ⊆ U, S.card ≤ k ∧ P S ∧ ∀ i ∉ S, a.val i = 1}

def thinBills (L k r : ℕ) (U : Finset ℕ) (P : Finset ℕ → Prop) [DecidablePred P] :=
  Submodule.span ℚ (Set.range fun a : Thin U k r P => bill L k U P a.val.val)

theorem change_one {M : Submodule ℚ (Chain ℚ Unit)} {F : Finset ℕ → Chain ℚ Unit}
    (h : mix F S = 0) (p : ∀ T, T ⊂ S → F T ∈ M) : F S ∈ M := by
  have t : S ∈ S.powerset := mem_powerset.mpr Subset.rfl
  have v : (∑ T ∈ S.powerset.erase S, ((-1:ℚ)^T.card) • F T) ∈ M := by
    apply M.sum_mem
    intro T m
    obtain ⟨e,g⟩ := mem_erase.mp m
    exact M.smul_mem _ (p T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp g,e⟩))
  unfold mix at h
  rw [sum_erase_eq_sub t,h,zero_sub] at v
  exact (M.smul_mem_iff (pow_ne_zero S.card (neg_ne_zero.mpr one_ne_zero))).mp
    (M.neg_mem_iff.mp v)

theorem compress (d : Down P) (p : P ∅) (a : Alphabet U r) (s : S ⊆ U) :
    bill L k U P (vary a.val S) ∈ thinBills L k r U P := by
  induction S using Finset.strongInductionOn
  · rename_i S ih
    by_cases v : S.card ≤ k ∧ P S
    · have h : ∀ i ∈ U, 0 < vary a.val S i ∧ vary a.val S i ≤ r+1 := by
        intro i m
        rw [vary]
        split
        · exact a.property i m
        omega
      exact Submodule.subset_span ⟨⟨⟨_,h⟩,S,s,v.1,v.2,fun i e => ite_eq_right e⟩,rfl⟩
    have e : S.Nonempty := by
      by_contra t
      rw [not_nonempty_iff_eq_empty.mp t] at v
      exact v ⟨Nat.zero_le _,p⟩
    apply change_one (F:=fun T => bill L k U P (vary a.val T))
      (low_degree a.val e _)
    · exact fun T t => ih T t (t.1.trans s)
    intro T m y
    obtain ⟨t,g⟩ := (mem_filter.mp m).2
    exact v ⟨(card_le_card y).trans t,d _ _ y g⟩

theorem unvaried (P : Finset ℕ → Prop) [DecidablePred P] (L k : ℕ)
    (U : Finset ℕ) (a : ℕ → ℕ) :
    bill L k U P (vary a U) = bill L k U P a := by
  rw [bill,bill,components,components]
  congr 1
  apply sum_congr rfl
  intro T m
  have s : T ⊆ U := mem_powerset.mp (mem_erase.mp (mem_filter.mp m).1).2
  have h : trace (vary a U) T = trace a T := by
    apply sum_congr rfl
    intro i n
    simp [vary,s n]
  rw [token,h,token]

theorem same_span (d : Down P) (p : P ∅) :
    thinBills L k r U P = LinearMap.range (charges L k r U P) := by
  rw [charges,Finsupp.range_linearCombination]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨a,rfl⟩
    exact Submodule.subset_span ⟨a.val,rfl⟩
  apply Submodule.span_le.mpr
  rintro x ⟨a,rfl⟩
  have t := compress (L:=L) (k:=k) d p a Subset.rfl
  rw [unvaried] at t
  exact t

theorem sparse_test (d : Down P) (p : P ∅) :
    Signed L k r U P ↔ cell 0 [] ∈ thinBills L k r U P := by
  rw [same_span d p,no_pricing,←ticket,not_not]

end
end Erdos1189.Pattern
