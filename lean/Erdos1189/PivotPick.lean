import Erdos1189.PivotCut
namespace Erdos1189.Pivot
open Finset Matrix Erdos1189.Register Erdos1189.Hankel
noncomputable section
open scoped Classical
variable {K α ι : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Optimize by retaining actual suffixes in order of price. At
most the state count survive per layer, even over a finite field
where a sum of the accepting scores could cancel. -/

def final (M : Machine K α) (d : ℕ → Finset α) (u : List ℕ) (b : Letters d u) :=
  M.first ⬝ᵥ right M d u b

def shortlist (M : Machine K α) (d : ℕ → Finset α) (u : List ℕ) (c : Price d) :=
  Selective.order (c u)
    ((bank (right M d) c u).filter fun b => decide (final M d u b ≠ 0))

def pick (M : Machine K α) (d : ℕ → Finset α) (u : List ℕ) (c : Price d) :=
  (shortlist M d u c).head?

variable {c : Price d} {b : Letters d u}

theorem on_list (h : b ∈ shortlist M d u c) : final M d u b ≠ 0 :=
  of_decide_eq_true (List.mem_filter.mp (List.mem_mergeSort.mp h)).2

theorem cheaper (p : ordered c) (h : final M d u b ≠ 0) :
    ∃ a ∈ shortlist M d u c, c u a ≤ c u b := by
  obtain ⟨a,m,e,t⟩ := propagate (reaches_right M d) p b (probe M.first) h
  exact ⟨a,List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨m,decide_eq_true t⟩),e⟩

theorem short (M : Machine K α) (d : ℕ → Finset α) (u : List ℕ) (c : Price d) :
    (shortlist M d u c).length ≤ width M := by
  rw [shortlist,Selective.order,List.length_mergeSort]
  exact (List.length_filter_le ..).trans (length ..)

theorem none_iff (p : ordered c) : pick M d u c = none ↔ ∀ b, final M d u b = 0 := by
  rw [pick,List.head?_eq_none_iff]
  constructor
  · intro l b
    by_contra v
    obtain ⟨a,e,_⟩ := cheaper p v
    simp [l] at e
  intro t
  exact List.eq_nil_iff_forall_not_mem.mpr fun b m => on_list m (t b)

theorem least (p : ordered c) (t : pick M d u c = some b) :
    final M d u b ≠ 0 ∧ ∀ a, final M d u a ≠ 0 → c u b ≤ c u a := by
  have y : (shortlist M d u c).Pairwise (fun i j => c u i ≤ c u j) :=
    Selective.sorted _ _
  rw [pick] at t
  cases e : shortlist M d u c with
  | nil => simp [e] at t
  | cons a l =>
    simp [e] at t
    subst a
    refine ⟨on_list (by rw [e]; exact List.mem_cons_self),fun z h => ?_⟩
    obtain ⟨q,m,r⟩ := cheaper p h
    rw [e] at m y
    rcases List.mem_cons.mp m with rfl|s
    · exact r
    exact ((List.pairwise_cons.mp y).1 q s).trans r

theorem word_value (M : Machine K α) (e : accepts d u a) :
    final M d u (word d a u e) = score M u a := by
  rw [final,spelled,score]

end
end Erdos1189.Pivot
