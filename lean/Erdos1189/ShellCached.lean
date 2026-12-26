import Erdos1189.ShellBank

namespace Erdos1189.Shell
open Finset Filter Topology Grid Transport Direct Split Erdos1189.Dense
open scoped Classical
noncomputable section

variable {k x n m T u : ℕ} {R D A : Mask}


/-! Skip repeats of an unchanged pool. At entry to height x the
previous height must have failed (including the artificial height 0).
The paired evaluation returns the witness and the number of calls. -/

variable {q b : ℕ}

def fresh (k x : ℕ) := if (Hull.stockAt (x-1)).card < (Hull.stockAt x).card then queries k x else 0

def newAt (k x : ℕ) :=
  if (Hull.stockAt (x-1)).card < (Hull.stockAt x).card then askAt k x else none

def cached (k : ℕ) : ℕ → ℕ → Option Mask × ℕ
  | 0,_ => (none,0)
  | n+1,x =>
    let amount := if k ≤ (Hull.stockAt x).card then fresh k x else 0
    match newAt k x with
    | none =>
      let rest := cached k n (x+1)
      (rest.1,amount+rest.2)
    | some A => (some A,amount)

def run (k : ℕ) := if 5 ≤ k then cached k (3 * 2^(k-3)) 1 else (none,0)

theorem static_box (eq : Hull.stockAt x = Hull.stockAt m) : Hull.box k x = Hull.box k m := by
  rw [Hull.box,Hull.box,eq]

theorem static_ask (eq : Hull.stockAt x = Hull.stockAt m) : askAt k x = askAt k m := by
  rw [askAt,askAt,eq,Hull.read,Hull.read,static_box eq]

theorem new_eq (e : askAt k (x-1) = none) : newAt k x = askAt k x := by
  rw [newAt]
  split
  · rfl
  next v =>
    have eq := eq_of_subset_of_card_le (pool_mono (Nat.sub_le x 1)) (le_of_not_gt v)
    exact e.symm.trans (static_ask eq)

theorem cached_eq (e : askAt k (x-1) = none) :
    cached k n x = (walk k n x,pay fresh k n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [cached,walk,pay,new_eq e]
    cases z : askAt k x with
    | none =>
      have t := ih (x:=x+1) (by simpa using z)
      simp only [t]
    | some A => simp only [add_zero]

theorem run_eq (k : ℕ) : run k = (solve k,expense fresh k) := by
  unfold run solve expense
  split
  next p =>
    apply cached_eq
    rw [askAt,ite_eq_right]
    simp [Hull.stockAt]
    omega
  · rfl

theorem cached_returns (h : 5 ≤ k) :
    ∃ A, (run k).1 = some A ∧ IsIrreducibleCoveringSet A ∧ A.card = k ∧
      IsLeast (largestModulus k) (height A) ∧ height A = (erdos_1189.parts.ii.answer k).1 := by
  rw [run_eq]
  exact returns h

theorem fresh_le (p : Short q b) (c : b ≤ k) (a : 0 < k) (f : (12+b*(b+1)) ≤ k)
    (t : 2*(Hull.stockAt x).card ≤ 3*k) :
    bank k q b (Hull.stockAt (x-1)).card + (if k ≤ (Hull.stockAt x).card then fresh k x else 0)
      ≤ bank k q b (Hull.stockAt x).card := by
  have g : bank k q b (Hull.stockAt (x-1)).card ≤ bank k q b (Hull.stockAt x).card :=
    bank_mono (card_le_card (pool_mono (Nat.sub_le _ _)))
  split
  next l =>
    rw [fresh]
    split
    next y =>
      have h := l.trans (low_card (A:=Hull.stockAt x) (filter_subset _ _))
      have u := (rare_count p c l).trans (rare_le (small_in_pool (f.trans h)) t q)
      exact (Nat.add_le_add_left u _).trans (bank_step a l t y)
    · simpa only [add_zero] using g
  · simpa only [add_zero] using g

theorem amortized (p : Short q b) (c : b ≤ k) (a : 0 < k) (f : (12+b*(b+1)) ≤ k)
    (y : m ∈ largestModulus k) (l : x ≤ m) (t : 2*(Hull.stockAt m).card ≤ 3*k) :
    bank k q b (Hull.stockAt (x-1)).card + pay fresh k n x ≤ bank k q b (Hull.stockAt m).card := by
  have g : bank k q b (Hull.stockAt x).card ≤ bank k q b (Hull.stockAt m).card :=
    bank_mono (card_le_card (pool_mono l))
  have b₁ := fresh_le (x:=x) p c a f
    ((Nat.mul_le_mul_left 2 (card_le_card (pool_mono l))).trans t)
  induction n generalizing x with
  | zero =>
    rw [pay]
    omega
  | succ n ih =>
    rw [pay,←add_assoc]
    apply le_trans (Nat.add_le_add_right b₁ _)
    split
    next z =>
      have u : x+1 ≤ m := lt_of_not_ge (fun e => sufficient y e z)
      simpa only [Nat.add_sub_cancel] using ih u
        (bank_mono (card_le_card (pool_mono u)))
        (fresh_le p c a f ((Nat.mul_le_mul_left 2 (card_le_card (pool_mono u))).trans t))
    · simpa only [add_zero] using g

end
end Erdos1189.Shell
