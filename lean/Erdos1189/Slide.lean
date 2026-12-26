import Erdos1189.Atlas
import Erdos1189.Optimal

namespace Erdos1189.Transport
open Finset Grid
variable {A : Mask} {d x n k : ℕ} {F : Collection}

def Certificate (k x : ℕ) (F : Collection) :=
  Represents k x F ∧ (tips k F).Nonempty ∧ Blocked k (roll x F)

/-- A positive generator and only divisibility obstructions one level down. -/
theorem boundary (r : Represents k x F) :
    Certificate k x F ↔ IsLeast (largestModulus k) x := by
  cases x with
  | zero =>
    have fail : ∀ t ∈ largestModulus k, ¬t ≤ 0 := by
      intro t e
      have := size_lower e
      omega
    constructor
    · rintro ⟨_,m,_⟩
      obtain ⟨z,e,h⟩ := r.present.mp m
      exact False.elim (fail z e h)
    · intro l
      exact False.elim (fail _ l.1 le_rfl)
  | succ x =>
    constructor
    · rintro ⟨_,m,stop⟩
      have ge (y : ℕ) (mem : y ∈ largestModulus k) : x+1 ≤ y := by
        by_contra! h
        exact (stop_iff _ _).mp stop (r.roll.present.mpr ⟨y,mem,Nat.le_of_lt_succ h⟩)
      obtain ⟨z,e,h⟩ := r.present.mp m
      exact ⟨(h.antisymm (ge z e)) ▸ e,fun {y} => ge y⟩
    · rintro ⟨m,lo⟩
      refine ⟨r,r.present.mpr ⟨_,m,le_rfl⟩,(stop_iff _ _).mpr ?_⟩
      intro h
      obtain ⟨z,e,l⟩ := r.roll.present.mp h
      exact Nat.not_succ_le_self _ ((lo e).trans l)

theorem Certificate.witness (h : Certificate k x F) (e : A ∈ tips k F) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ IsGreatest (A : Set ℕ) x := by
  obtain ⟨b,c⟩ := mem_filter.mp e
  have ir := h.1.critical b
  have hg := isGreatest_max' A ir.1.nonempty
  have le := (h.1.trim.1 A b).2.2 _ hg.1
  have ge := ((boundary h.1).mp h).2 (show _ ∈ largestModulus k from ⟨A,ir,c,hg⟩)
  exact ⟨ir,c,le.antisymm ge ▸ hg⟩

def slide (k : ℕ) : ℕ → Collection → ℕ × Collection
  | 0,F => (0,F)
  | x+1,F =>
    let G := roll (x+1) F
    if Blocked k G then (x+1,F) else slide k x G

theorem slide_ok (r : Represents k x F) (hit : ¬Blocked k F) :
    Certificate k (slide k x F).1 (slide k x F).2 := by
  induction x generalizing F with
  | zero =>
    obtain ⟨z,e,l⟩ := r.present.mp (not_not.mp (mt (stop_iff _ _).mpr hit))
    have := size_lower e
    omega
  | succ x ih =>
    rw [slide]
    split
    · exact ⟨r,not_not.mp (mt (stop_iff _ _).mpr hit),‹_›⟩
    · exact ih r.roll ‹_›

def search (k : ℕ) : ℕ → ℕ → Option (ℕ × Collection)
  | 0,x => if Blocked k (top k x) then none else some (slide k x (top k x))
  | t+1,x => if Blocked k (top k x) then search k t (x*2) else some (slide k x (top k x))

def solve (k : ℕ) := search k k (k+1)

theorem search_ok {t : ℕ} (e : search k t x = some (n,F)) :
    Certificate k n F := by
  have ok {x} (hit : ¬Blocked k (top k x)) (e : some (slide k x (top k x)) = some (n,F)) :
      Certificate k n F := by
    have H := slide_ok (at_top k x) hit
    rwa [Option.some.inj e] at H
  induction t generalizing x with
  | zero =>
    rw [search] at e
    split at e
    · contradiction
    · exact ok ‹_› e
  | succ t ih =>
    rw [search] at e
    split at e
    · exact ih e
    · exact ok ‹_› e

theorem search_exists {t : ℕ} (mem : n ∈ largestModulus k) (bd : n ≤ x*2^t) :
    ∃ z G, search k t x = some (z,G) := by
  induction t generalizing x with
  | zero =>
    have m := (at_top k x).present.mpr ⟨n,mem,by simpa using bd⟩
    rw [search,ite_eq_right (mt (stop_iff _ _).mp (not_not.mpr m))]
    exact ⟨_,_,rfl⟩
  | succ t ih =>
    rw [search]
    split
    · exact ih (by simpa only [pow_succ',mul_assoc] using bd)
    · exact ⟨_,_,rfl⟩

theorem solve_exact (hk : 5 ≤ k) :
    ∃ z G, solve k = some (z,G) ∧ Certificate k z G ∧ IsLeast (largestModulus k) z := by
  have mem := (sharp_maximum k hk).1
  have bd : 3 * 2^(k-3) ≤ (k+1)*2^k :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  obtain ⟨z,G,e⟩ := search_exists mem bd
  have h := search_ok e
  exact ⟨z,G,e,h,(boundary h.1).mp h⟩

theorem solve_eq (k : ℕ) : (solve k).map Prod.fst = minimum k := by
  by_cases hk : 5 ≤ k
  · obtain ⟨z,G,e,_,lo⟩ := solve_exact hk
    obtain ⟨n,eq,l⟩ := minimum_exact hk
    rw [e,eq,lo.unique l]
    rfl
  · rw [minimum_none.mpr (by omega)]
    cases e : solve k with
    | none => rfl
    | some y =>
      obtain ⟨n,F⟩ := y
      have h := search_ok e
      obtain ⟨A,ir,c,_⟩ := ((boundary h.1).mp h).1
      exact False.elim (hk ((admissible_size k).mp ⟨A,ir,c⟩))

end Erdos1189.Transport
