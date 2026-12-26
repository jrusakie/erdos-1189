import Erdos1189.DegreeBound
/-! Read one coefficient and pass to the budget with one fewer row. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}

def coeff (k i n : ℕ) : Chain K Z →ₗ[K] Chain K Z :=
  extend fun b l =>
    if b i = n ∧ (b.erase i).support.card ≤ k then cell (b.erase i) l else 0

theorem coeff_cell :
    coeff k i n (cell (K:=K) b l) =
      if b i = n ∧ (b.erase i).support.card ≤ k then cell (b.erase i) l else 0 :=
  extend_cell _

theorem erased (t : b i ≠ 0) : (b.erase i).support.card ≤ k ↔ b.support.card ≤ k+1 := by
  rw [Finsupp.support_erase,card_erase_of_mem (Finsupp.mem_support_iff.mpr t)]
  omega

theorem coeff_tag (z : Z) (x : Chain K Z) :
    coeff k i n (tag z x) = tag z (coeff k i n x) := by
  induction x using build with
  | h0 => simp
  | add x y h g => simp only [map_add,h,g]
  | mul t b l => simp only [map_smul,tag_cell,coeff_cell]; split <;> simp

theorem Legal.take (p : Legal U (k+1) x) (i n : ℕ) :
    Legal (U.erase i) k (coeff k i n x) := by
  apply under p
  · rw [map_zero]; exact .zero _ _
  · intros x y s t; rw [map_add]; exact .add s t
  · intro a b l q
    rw [map_smul,coeff_cell]
    split
    next t =>
      exact (Legal.term ⟨by rw [Finsupp.support_erase]; exact erase_subset_erase i q.1,t.2⟩).scale _
    · rw [smul_zero]; exact .zero _ _

theorem Below.take (p : Below j m x) (k i n : ℕ) :
    Below j m (coeff k i n x) := by
  apply under p
  · rw [map_zero]; exact .zero _ _
  · intros x y s t; rw [map_add]; exact .add s t
  · intro a b l q
    rw [map_smul,coeff_cell]
    split
    · exact (Below.atom (by rw [Finsupp.erase_apply]; split; exact Nat.zero_le _; exact q) l).scale _
    · rw [smul_zero]; exact .zero _ _

theorem Below.lost (p : Below i m x) (t : m < n) (k : ℕ) : coeff k i n x = 0 := by
  apply under p
  · rw [map_zero]
  · intros x y s t; rw [map_add,s,t,add_zero]
  · intro a b l q
    have ne := (lt_of_le_of_lt q t).ne
    simp [coeff_cell,ne]

theorem Legal.recover (p : Legal U (k+1) x) (m : ℕ) (s : Below i (m+1) x) :
    Below i m (x - bump (k+1) (step i (m+1)) (coeff k i (m+1) x)) := by
  apply under (within.both p s)
  · simp only [map_zero,sub_zero]; exact .zero _ _
  · intro x y g h
    rw [map_add,map_add,←sub_add_sub_comm]
    exact .add g h
  · intro t b l q
    obtain ⟨g,f⟩ := q
    rw [map_smul,map_smul,← smul_sub,coeff_cell]
    apply Below.scale
    by_cases h : b i = m+1
    · rw [ite_eq_left ⟨h,(erased (show b i ≠ 0 by omega)).mpr g.2⟩,bump_cell,
        step,←h,Finsupp.erase_add_single,ite_eq_left g.2,sub_self]
      exact .zero _ _
    · rw [ite_eq_right (fun v => h v.1),map_zero,sub_zero]
      exact .atom (by omega) _

theorem Legal.lower (p : Legal U (k+1) x) (s : Below i (m+1) x)
    (v : coeff k i (m+1) x = 0) : Below i m x := by
  have g := p.recover m s
  rwa [v,map_zero,sub_zero] at g


theorem reenter (p : Legal U k x) (t : i ∉ U) (n : ℕ) :
    Legal (insert i U) (k+1) (bump (k+1) (step i n) x) ∧
    Below i n (bump (k+1) (step i n) x) ∧
    coeff k i n (bump (k+1) (step i n) x) = x := by
  apply under p
  · rw [map_zero,map_zero]
    exact ⟨.zero _ _,.zero _ _,rfl⟩
  · intro x y g h
    rw [map_add,map_add,g.2.2,h.2.2]
    exact ⟨.add g.1 h.1,.add g.2.1 h.2.1,rfl⟩
  · intro a b l q
    have ne : i ∉ b.support := fun h => t (q.1 h)
    have e := Finsupp.notMem_support_iff.mp ne
    have s : (b+step i n).support ⊆ insert i b.support := by
      by_cases h : n = 0
      · simp [h,step]
      rw [plus_support,step_support (Nat.pos_of_ne_zero h),union_singleton]
    have w : (b+step i n).support.card ≤ k+1 :=
      (card_le_card s).trans ((card_insert_le ..).trans (Nat.add_le_add_right q.2 _))
    have v : (b+step i n) i = n := by simp [e]
    have m : (b+step i n).erase i = b := by
      ext j
      by_cases h : i = j
      · subst j; simp [e]
      · simp [Ne.symm h,step_off h]
    rw [map_smul,bump_cell,ite_eq_left w,map_smul,coeff_cell,m,v,
      ite_eq_left ⟨rfl,q.2⟩]
    exact ⟨(Legal.term ⟨s.trans (insert_subset_insert i q.1),w⟩).scale _,
      (Below.atom v.le _).scale _,rfl⟩


theorem Legal.row (p : Legal U k x) (t : ∀ i ∈ u, i ∈ U) (a : Z → ℕ → K) (z : Z) :
    Legal U k (product a k z u x) := by
  induction u with
  | nil => exact p
  | cons i u ih =>
    rw [product_cons]
    exact (ih (fun _ m => t _ (List.mem_cons_of_mem _ m))).act (t _ (List.mem_cons_self ..)) _

theorem Legal.boundary (p : Legal U k x) (t : ∀ i ∈ u, i ∈ U) (a : Z → ℕ → K) :
    Legal U k (delta a k u x) := by
  apply under p
  · rw [map_zero]; exact .zero _ _
  · intros x y s t; rw [map_add]; exact .add s t
  · intro j b l q
    rw [map_smul]
    apply Legal.scale
    induction l with
    | nil => rw [delta_empty]; exact .zero _ _
    | cons z l ih =>
      rw [delta_cons]
      exact ((Legal.term q).row t a z).sub (ih.tagged z)

end
end Erdos1189.Span
