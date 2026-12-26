import Erdos1189.JcGate

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

namespace Pruned
open Fixed
variable {k : ℕ} {D : Mask} {f : Probe}

/-! The numerical counter agrees with the negative reports in the
original multiset, including every scan during descent. -/
noncomputable def denials (k : ℕ) (u : Multiset Mask) : ℕ :=
  (u.filter (fun A => k ≤ A.card ∧ ¬ IsCoveringSet A)).card

theorem denials_add (k : ℕ) (D : Mask) (u : Multiset Mask) :
    denials k (D ::ₘ u) = denials k u + if k ≤ D.card ∧ ¬IsCoveringSet D then 1 else 0 := by
  by_cases a : k ≤ D.card ∧ ¬IsCoveringSet D <;> simp [denials,a]

theorem denials_singleton (k : ℕ) (D : Mask) :
    denials k {D} = if k ≤ D.card ∧ ¬ IsCoveringSet D then 1 else 0 := by
  change denials k (D ::ₘ 0) = _
  rw [denials_add,show denials k 0 = 0 by rfl,zero_add]

theorem fall_clean (t : FixedTest f) (w : IsCoveringSet D) (n k : ℕ) :
    denials k (fall f k n D).2 = 0 := by
  induction n generalizing D with
  | zero => simp [denials,fall]
  | succ n ih =>
    obtain ⟨a,b⟩ := t k D w.1
    rw [fall]
    rw [ite_eq_left (a.mpr w)]
    split
    next h =>
      have c := ((b _).mp (mem_filter.mp (min'_mem _ h)).2).2
      simp only [Fixed.charge,denials_add,ih c,w,not_true_eq_false,and_false,↓reduceIte]
    · simp [denials_singleton,w]

theorem fall_negative (t : FixedTest f) (v : ∀ i ∈ D, 1 < i) (h : k ≤ D.card) :
    denials k (fall f k (D.card+1-k) D).2 = if IsCoveringSet D then 0 else 1 := by
  split
  next y => exact fall_clean t y _ _
  next y =>
    rw [show D.card+1-k = D.card-k+1 by omega,fall]
    rw [ite_eq_right (mt (t k D v).1.mp y)]
    simp [denials_singleton,y,h]

theorem gate_count (t : FixedTest f) (v : ∀ i ∈ D, 1 < i) (h : k ≤ D.card) (l : 5 ≤ k) :
    (gate f k D).2.2 = denials k (gate f k D).1.2 := by
  rw [gate_eq h,miss_eq t v,node]
  have lt := (front_lt (D:=D) l).not_ge
  by_cases w : edge k < D.card
  · simp [w,denials]
  · simp only [w,↓reduceIte,false_or]
    by_cases y : none ∈ f k (front k D)
    · have u := extend_cover ((t _ _ (fun j m => v j (mem_inter.mp m).1)).1.mp y)
        v (show front k D ⊆ D from inter_subset_left)
      simp [denials_singleton,u,lt,y]
    · simp only [y,denials_add,lt,false_and,↓reduceIte,add_zero]
      exact (fall_negative t v h).symm

end Pruned

end Erdos1189.Sieved
