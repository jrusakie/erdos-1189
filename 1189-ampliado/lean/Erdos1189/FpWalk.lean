import Erdos1189.FpTree

/-! Advance over heights exactly as in the original loop.
The first component records the same answer and all the same scans. -/
namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}
variable {f : Probe}

namespace Fp

def countedAttempt (f : Probe) (k x : ℕ) : Report × ℕ :=
  let U := Hull.stockAt x
  if k ≤ U.card ∧ (Hull.stockAt (x-1)).card < U.card then
    let a := countedTree f k (U.card+1) ∅ U
    ((if h : a.1.1.Nonempty then some (readOne a.1.1 h) else none,a.1.2),a.2)
  else ((none,0),0)

def countedLoop (f : Probe) (k : ℕ) : ℕ → ℕ → Report × ℕ
  | 0,_ => ((none,0),0)
  | n+1,x =>
    let a := countedAttempt f k x
    match a.1.1 with
    | none =>
      let r := countedLoop f k n (x+1)
      ((r.1.1,a.1.2+r.1.2),a.2+r.2)
    | some A => ((some A,a.1.2),a.2)

theorem countedAttempt_eq (f : Probe) (k x : ℕ) :
    (countedAttempt f k x).1 = attempt f k x := by
  simp only [countedAttempt,attempt,rootTree]
  split
  · exact congrArg (fun a : Outcome =>
      ((if h : a.1.Nonempty then some (readOne a.1 h) else none),a.2))
      (countedTree_eq f k ((Hull.stockAt x).card+1) ∅ (Hull.stockAt x))
  · rfl

theorem countedLoop_eq (f : Probe) (k n x : ℕ) :
    (countedLoop f k n x).1 = loop f k n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [countedLoop,loop]
    simp only [countedAttempt_eq,ih]
    cases (attempt f k x).1 <;> rfl

theorem loop_pay (p : Short q b) (e : b ≤ cutoff k) (t : FixedTest f) (l : 5 ≤ k)
    (v : m ∈ largestModulus k) (d : 12+b*(b+1) ≤ k)
    (c : 3*(Hull.stockAt m).card ≤ 4*k) (s : x ≤ m) (n : ℕ) :
    8 * fund k q b (Hull.stockAt (x-1)).card + (countedLoop f k n x).2 ≤
      8 * fund k q b (Hull.stockAt m).card := by
  induction n generalizing x with
  | zero =>
    simp only [countedLoop,add_zero]
    exact Nat.mul_le_mul_left _ (fund_mono _ _ _
      (card_le_card (pool_mono ((Nat.sub_le x 1).trans s))))
  | succ n ih =>
    have u := pool_mono s
    have bill : 8 * fund k q b (Hull.stockAt (x-1)).card + (countedAttempt f k x).2 ≤
        8 * fund k q b (Hull.stockAt x).card := by
      simp only [countedAttempt]
      split
      next h =>
        have r := h.1.trans (low_card (A:=Hull.stockAt x) (filter_subset _ _))
        have g := root_pay p e t l (Hull.valid x) h.1
        have z := card_le_card u
        have a := fund_step (q:=q) (by omega : 0 < k) h.1 (by omega) h.2
          (small_in_pool (d.trans r))
        exact (Nat.add_le_add_left g _).trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ a)
      · rw [add_zero]
        exact Nat.mul_le_mul_left _ (fund_mono _ _ _
          (card_le_card (pool_mono (Nat.sub_le x 1))))
    rw [countedLoop]
    dsimp only
    split
    next z =>
      rw [countedAttempt_eq] at z
      have lt : x < m := s.lt_of_ne (by rintro rfl; exact done_at t l v z)
      have z' := ih (x:=x+1) lt
      rw [Nat.add_sub_cancel] at z'
      dsimp only
      rw [←add_assoc]
      exact (Nat.add_le_add_right bill _).trans z'
    · exact bill.trans (Nat.mul_le_mul_left _ (fund_mono _ _ _ (card_le_card u)))

end Fp

end
end Erdos1189.Fixed
