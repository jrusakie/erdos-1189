import Erdos1189.FibrePeak
/-! The polynomial has the prescribed eigenvalues and does not vanish at that point. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}


open Row

theorem face_eigen (q : Fits a k u.toFinset S t) (p : Singles a S t h)
    (v : List ℕ) (s : ∀ i ∈ v, i ∈ S) (m : i ∉ S ∨ i ∈ v) :
    Made a k u (factor k i (t i) (factorsOf a k u S h v)) := by
  induction v with
  | nil =>
    have n := m.resolve_right (List.not_mem_nil)
    have c : ¬ (stepAll S + step i 1).support.card ≤ k := by
      rw [plus_support,stepAll_set,step_support Nat.one_pos,union_comm,singleton_union,
        card_insert_of_notMem n,q.size]
      exact Nat.not_succ_le_self _
    rw [factorsOf,factor_apply,q.off i n,zero_smul,sub_zero,bump_cell,ite_eq_right c]
    exact Made.nil ..
  | cons j v ih =>
    rw [factorsOf]
    by_cases b : i = j
    · subst j
      have n := s _ (List.mem_cons_self ..)
      have d := List.mem_toFinset.mp (q.inside n)
      have g := whole_row (a:=a) (face_valid (h:=h) q v) (face_ground ..) (h i)
      rw [product_perm (List.perm_cons_erase d),product_cons] at g
      rw [p.picks i n]
      exact g
    rw [factor_product]
    refine product_made (ih (fun _ m => s _ (List.mem_cons_of_mem _ m)) ?_)
        (fun _ g => List.erase_subset g)
    exact m.imp_right fun l => (List.mem_cons.mp l).resolve_left b

theorem peak_eigen (q : Fits a k u.toFinset S t) (p : Singles a S t h) :
    Eigen a k u (peak a k u S h) t :=
  fun i _ => face_eigen q p _ (fun _ m => (mem_sort _).mp m)
    ((em (i ∈ S)).symm.imp_right (mem_sort _).mpr)

theorem read_row (q : Fits a k U S t) (g : Span.test S t x ≠ 0)
    (s : ∀ i ∈ v, t i ≠ a z i) : Span.test S t (product a k z v x) ≠ 0 := by
  induction v with
  | nil => exact g
  | cons i v ih =>
    rw [product_cons,factor_apply,map_sub,test_bump q.size.le,scalar_step q,map_smul,
      smul_eq_mul,←sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (s i (by simp))) (ih (fun _ m =>
      s _ (List.mem_cons_of_mem _ m)))

theorem face_ne (code : ∀ z i, a z i ≠ 0) (d : u.Nodup)
    (q : Fits a k u.toFinset S t) (p : Singles a S t h)
    (v : List ℕ) (s : ∀ i ∈ v, i ∈ S) :
    Span.test S t (factorsOf a k u S h v) ≠ 0 := by
  induction v with
  | nil =>
    rw [factorsOf,test_cell,weight,stepAll_set,ite_eq_left Subset.rfl]
    exact prod_ne_zero_iff.mpr (fun i m => pow_ne_zero _ (q.on i m))
  | cons j v ih =>
    rw [factorsOf]
    apply read_row q (ih fun _ g => s _ (List.mem_cons_of_mem _ g))
    intro i m
    by_cases n : i ∈ S
    · exact p.only j (s _ (by simp)) i n (fun e => d.not_mem_erase (e ▸ m))
    rw [q.off i n]
    exact (code _ _).symm

theorem peak_ne (code : ∀ z i, a z i ≠ 0) (d : u.Nodup)
    (q : Fits a k u.toFinset S t) (p : Singles a S t h) :
    Span.test S t (peak a k u S h) ≠ 0 := face_ne code d q p _ fun _ m => (mem_sort _).mp m

end
end Erdos1189.Fibre
