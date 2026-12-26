import Erdos1189.FaScan

/-! Accounting for visits. An unordered log records one entry per center
assignment, one per exterior assignment of an admissible split, and one per
local trial on either side with that exterior. The multiset keeps repeated
visits. This is a mathematical trace, not storage required by the scan. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

inductive Visit where
  | centered (c : Piece → ℕ) (e : Piece → Mask) (a : Grid.Choice)
  | exterior (i : Piece) (r : ℕ) (P : Mask) (a : Grid.Choice)
  | localTrial (i : Piece) (r : ℕ) (P : Mask) (a : Grid.Choice) (left : Bool) (b : Grid.Choice)

structure Walk where
  out : Finset (Option ℕ)
  visits : Multiset Visit

namespace Walk

def loop {α : Type} (I : Finset α) (f : α → Walk) : Walk :=
  ⟨I.biUnion fun i => (f i).out, ∑ i ∈ I, (f i).visits⟩

def trial (v : Visit) (D H S : Mask) (a : Grid.Choice) : Walk :=
  ⟨answers D H S a, {v}⟩

def both (v : Visit) (l r : Walk) : Walk :=
  ⟨l.out ∩ r.out, {v} + l.visits + r.visits⟩

def centers (k : ℕ) (D H : Mask) : Walk :=
  loop (centerKeys k D) fun c => loop (errors k D) fun e =>
    loop (batch k D c e) fun a => trial (.centered c e a) D H D a

def forks (k : ℕ) (D H : Mask) : Walk :=
  loop (pieces k D) fun i => loop (range (i.1+1)) fun r =>
    loop (parts k D i) fun P =>
      let B := block k D i
      let O := D \ B
      let L := focus H i.1 r
      loop (allMarks O) fun a =>
        let check (left : Bool) (G S : Mask) :=
          loop (allMarks S) fun b =>
            trial (.localTrial i r P a left b) D G (O ∪ S) (mergeMarks O a b)
        both (.exterior i r P a) (check true L P) (check false (H \ L) (B \ P))

theorem centers_out (k : ℕ) (D H : Mask) : (centers k D H).out = centerAnswers k D H :=
  rfl

theorem forks_out (k : ℕ) (D H : Mask) : (forks k D H).out = forkAnswers k D H :=
  rfl

theorem loop_card {α : Type} (I : Finset α) (f : α → Walk) :
    (loop I f).visits.card = ∑ i ∈ I, (f i).visits.card := by
  unfold loop
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I h ih => simp [sum_insert h,ih]

theorem centers_card (k : ℕ) (D H : Mask) : (centers k D H).visits.card = centerVisits k D := by
  simp only [centers,loop_card,trial,Multiset.card_singleton,Finset.sum_const,
    smul_eq_mul,mul_one,centerVisits]

theorem forks_card (k : ℕ) (D H : Mask) : (forks k D H).visits.card = forkVisits k D := by
  simp only [forks,loop_card,both,Multiset.card_add,trial,Multiset.card_singleton,
    Finset.sum_const,smul_eq_mul,mul_one,forkVisits]

end Walk

def tracedScan (k : ℕ) (D : Mask) : Walk :=
  let H := range (period D)
  let c := Walk.centers k D H
  let f := Walk.forks k D H
  ⟨c.out ∪ f.out, c.visits + f.visits⟩

theorem tracedScan_out (k : ℕ) (D : Mask) : (tracedScan k D).out = scan k D := rfl

theorem tracedScan_card (k : ℕ) (D : Mask) :
    (tracedScan k D).visits.card = centerVisits k D + forkVisits k D := by
  simp only [tracedScan,Multiset.card_add,Walk.centers_card,Walk.forks_card]

end
end Erdos1189.Fixed
