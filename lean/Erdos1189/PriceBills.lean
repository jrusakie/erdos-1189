import Erdos1189.RestrictedPrice
/-! Columns for the signed dual of the rational identity. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Erdos1189.Phase Erdos1189.Row
variable {P : Finset ℕ → Prop} [DecidablePred P]


def subtotal (L k : ℕ) (U : Finset ℕ) (P : Finset ℕ → Prop) [DecidablePred P]
    (a : ℕ → ℕ) : Chain ℚ Unit :=
  ∑ T ∈ (groups L k U a).filter P, cell (trace a T) []

def bill (L k : ℕ) (U : Finset ℕ) (P : Finset ℕ → Prop) [DecidablePred P]
    (a : ℕ → ℕ) : Chain ℚ Unit :=
  cell 0 [] - subtotal L k U P a

abbrev Alphabet (U : Finset ℕ) (r : ℕ) := {a : ℕ → ℕ // ∀ i ∈ U, 0 < a i ∧ a i ≤ r+1}

theorem alphabet_pos (w : Alphabet U r) (i : ℕ) (m : i ∈ U) : 0 < w.val i := (w.property i m).1

theorem nonzero_trace (h : ∀ i ∈ U, 0 < a i) (t : T ∈ groups L k U a) : trace a T ≠ 0 := by
  intro e
  have x := mem_groups.mp t
  have v := trace_support (T:=T) (fun i m => h i (x.2.1 m))
  exact x.1 (v.symm.trans (by rw [e,Finsupp.support_zero]))

theorem bill_read (P : Finset ℕ → Prop) [DecidablePred P] (l : Pattern.Form)
    (h : ∀ i ∈ U, 0 < a i) :
    l (bill L k U P a) = listen l 0 - score L k U (prune P (listen l)) a := by
  rw [bill,map_sub,subtotal,map_sum,sum_filter,score]
  congr 1
  apply sum_congr rfl
  intro T t
  rw [prune,trace_support (T:=T) (fun i m => h i ((mem_groups.mp t).2.1 m))]
  rfl

theorem empty_score (P : Finset ℕ → Prop) [DecidablePred P] (h : ∀ i ∈ U, 0 < a i) :
    score L k U (prune P (Function.update p 0 1)) a = score L k U (prune P p) a := by
  apply sum_congr rfl
  intro T m
  rw [prune,prune,Function.update_of_ne (nonzero_trace h m)]

def charges (L k r : ℕ) (U : Finset ℕ) (P : Finset ℕ → Prop) [DecidablePred P] :=
  Finsupp.linearCombination ℚ (fun a : Alphabet U r => bill L k U P a.val)

theorem ticket (P : Finset ℕ → Prop) [DecidablePred P] :
    cell 0 [] ∉ LinearMap.range (charges L k r U P) ↔ ∃ p, identity L k r U (prune P p) := by
  rw [charges,Finsupp.range_linearCombination,separate]
  constructor
  · rintro ⟨l,e,h⟩
    refine ⟨listen l,fun a w => ?_⟩
    have t : l (bill L k U P a) = 0 := LinearMap.mem_ker.mp (h
      (Submodule.subset_span (Set.mem_range_self (f:=fun a : Alphabet U r =>
        bill L k U P a.val) ⟨a,w⟩)))
    rw [bill_read P _ (fun i m => (w i m).1),e,sub_eq_zero] at t
    exact t.symm
  rintro ⟨p,h⟩
  refine ⟨read (Function.update p 0 1),by simp [read_all],Submodule.span_le.mpr ?_⟩
  rintro x ⟨a,rfl⟩
  apply LinearMap.mem_ker.mpr
  change read _ (bill L k U P a.val) = 0
  rw [bill_read P _ (alphabet_pos a),read_all,empty_score P (alphabet_pos a),
      Function.update_self,h _ a.property,sub_self]

end
end Erdos1189.Pattern
