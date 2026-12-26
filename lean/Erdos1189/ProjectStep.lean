import Erdos1189.Leading
/-! Project the leading face of a boundary to a smaller budget. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}

theorem coeff_up (x : Chain K Z) :
    coeff k i (n+1) (bump (k+1) (step i 1) x) = coeff k i n x := by
  induction x using build with
  | h0 => simp
  | add x y f g => simp only [map_add,f,g]
  | mul t b l =>
    have e : (b+step i 1).erase i = b.erase i := by
      simp [Finsupp.erase_add,step]
    have v : (b+step i 1) i ≠ 0 := by simp
    rw [map_smul,map_smul,map_smul,bump_cell,coeff_cell]
    have y := erased (k:=k) v
    rw [e] at y
    split
    next h =>
      simp only [coeff_cell,e,Finsupp.add_apply,step_at,add_left_inj]
    next h =>
      rw [map_zero,ite_eq_right (fun v => h (y.mp v.2))]

theorem coeff_other (ne : i ≠ j) (x : Chain K Z) :
    coeff k i n (bump (k+1) (step j 1) x) = bump k (step j 1) (coeff k i n x) := by
  induction x using build with
  | h0 => simp
  | add x y f g => simp only [map_add,f,g]
  | mul t b l =>
    have e : (b+step j 1).erase i = b.erase i + step j 1 := by
      rw [Finsupp.erase_add,step,Finsupp.erase_single_ne ne]
    have g : (b+step j 1) i = b i := by rw [Finsupp.add_apply,step_off ne.symm,add_zero]
    have p : (b.erase i).support ⊆ (b.erase i + step j 1).support := by
      rw [plus_support]
      exact subset_union_left
    have q : (b.erase i + step j 1).support.card ≤ k → (b+step j 1).support.card ≤ k+1 := by
      rw [←e,Finsupp.support_erase]
      intro h
      by_cases w : i ∈ (b+step j 1).support
      · rw [card_erase_of_mem w] at h; omega
      · rw [erase_eq_of_notMem w] at h; omega
    rw [map_smul,map_smul,map_smul,map_smul,bump_cell,coeff_cell]
    split <;> rename_i h
    · rw [coeff_cell,e,g]
      split
      next y =>
        rw [ite_eq_left ⟨y.1,(card_le_card p).trans y.2⟩,bump_cell,ite_eq_left y.2]
      next y =>
        split
        next w => rw [bump_cell,ite_eq_right (fun v => y ⟨w.1,v⟩)]
        · rw [map_zero]
    · rw [map_zero]
      split
      · rw [bump_cell,ite_eq_right (fun v => h (q v))]
      · rw [map_zero]

theorem coeff_row (e : i ∉ u) (x : Chain K Z) :
    coeff k i n (product a (k+1) z u x) = product a k z u (coeff k i n x) := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    simp only [List.mem_cons,not_or] at e
    rw [product_cons,product_cons,factor_apply,factor_apply,map_sub,map_smul,
      coeff_other e.1,ih e.2]

theorem leading_row (e : i ∉ u) (p : Below i n x) :
    coeff k i (n+1) (product a (k+1) z (i::u) x) = product a k z u (coeff k i n x) := by
  rw [product_cons,factor_apply,map_sub,map_smul,coeff_up,coeff_row e,coeff_row e,
    p.lost (Nat.lt_succ_self _),map_zero,smul_zero,sub_zero]

theorem leading (e : i ∉ u) (p : Below i n x) :
    coeff k i (n+1) (delta a (k+1) (i::u) x) = delta a k u (coeff k i n x) := by
  apply under p
  · simp
  · intros x y s t; simp only [map_add,s,t]
  · intro j b l q
    simp only [map_smul]
    congr 1
    induction l with
    | nil => rw [delta_empty,map_zero,coeff_cell]; split <;> simp
    | cons z l ih =>
      rw [←tag_cell,delta_tag,map_sub,coeff_tag,ih,coeff_tag,delta_tag,
        leading_row e (Below.atom q l)]

end
end Erdos1189.Span
