import Erdos1189.LaGuard

namespace Erdos1189.Sieved.Meter
open Finset Grid Fixed
open scoped Classical

/-- Charge the full rectangle of point, row and flag slots even when
the sweep returns early. -/
def score (n : ℕ) (zone : ℕ → Bool) (S : Mask) (a : Grid.Choice) (F : Gc.Votes) : Tally :=
  (Ga.score n zone S a F, (n+1)*(S.card+1)^2)

variable {α : Type} [DecidableEq α]

def choose (A : α → Mask) (pay : (α → ℕ) → Tally) :
    List α → (α → ℕ) → Tally
  | [],a =>
    let z := pay a
    (z.1,1+z.2)
  | i::is,a => gather (A i) fun u =>
    choose A pay is (Function.update a i u)

theorem choose_votes (A : α → Mask) (pay : (α → ℕ) → Tally)
    (ds : List α) (a : α → ℕ) :
    (choose A pay ds a).1 = Gc.choose A (fun f => (pay f).1) ds a := by
  induction ds generalizing a with
  | nil => rfl
  | cons i ds ih => simp only [choose,Gc.choose,gather_votes,ih]

def rows (D : Mask) (A : ℕ → Mask) (pay : Grid.Choice → Tally) :=
  choose A pay (D.sort (· ≤ ·)) (fun _ => 0)

theorem rows_votes (D : Mask) (A : ℕ → Mask) (pay : Grid.Choice → Tally) :
    (rows D A pay).1 = Gc.rows D A (fun f => (pay f).1) :=
  choose_votes .. 

/-- All prefix choices are charged, including those with no child.
The product uses the original (positive) sizes of the letters. -/
theorem choice_cap (A : ℕ → Mask) (pay : Grid.Choice → Tally) (H : ℕ)
    (cap : ∀ f, (pay f).2 ≤ H) (ds : List ℕ) (nd : ds.Nodup)
    (pos : ∀ x ∈ ds, 0 < x) (le : ∀ x ∈ ds, (A x).card ≤ x) (a : Grid.Choice) :
    (choose A pay ds a).2 ≤ (ds.length+1+H) * ∏ x ∈ ds.toFinset, x := by
  induction ds generalizing a with
  | nil =>
    simp only [choose,List.length_nil,List.toFinset_nil,prod_empty,mul_one]
    exact Nat.add_le_add_left (cap a) _
  | cons i ds ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp nd
    have d : 0 < i := pos i List.mem_cons_self
    have p : ∀ x ∈ ds, 0 < x := fun x h => pos x (List.mem_cons_of_mem _ h)
    have z : 0 < ∏ x ∈ ds.toFinset, x :=
      Finset.prod_pos fun x m => p x (List.mem_toFinset.mp m)
    have b := ih n p (fun x h => le x (List.mem_cons_of_mem _ h))
    rw [choose,gather_cost,List.length_cons,List.toFinset_cons,
      prod_insert (show i ∉ ds.toFinset by simpa using out)]
    refine (Nat.add_le_add (show 1 ≤ i * ∏ x ∈ ds.toFinset, x from Nat.mul_pos d z)
        (sum_le_sum (fun r (_ : r ∈ A i) => b (Function.update a i r)))).trans ?_
    rw [sum_const,smul_eq_mul]
    refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le i List.mem_cons_self)) _).trans ?_
    exact le_of_eq (by ring)

theorem rows_cost (D : Mask) (A : ℕ → Mask) (pay : Grid.Choice → Tally) (H : ℕ)
    (pos : ∀ x ∈ D, 0 < x) (le : ∀ x ∈ D, (A x).card ≤ x)
    (cap : ∀ f, (pay f).2 ≤ H) :
    (rows D A pay).2 ≤ (D.card+1+H) * (allMarks D).card := by
  rw [rows,allMarks_card]
  simpa only [length_sort,sort_toFinset] using
    choice_cap A pay H cap _ (sort_nodup D (· ≤ ·))
      (fun x m => pos x (mem_sort _ |>.mp m))
      (fun x m => le x (mem_sort _ |>.mp m)) (fun _ => 0)

end Erdos1189.Sieved.Meter
