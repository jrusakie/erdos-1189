import Erdos1189.OriginTest
import Erdos1189.LocalTrain
/-! Unbranched learning in a fixed arithmetic matrix. -/
namespace Erdos1189.Row
open Finset Erdos1189.Span Erdos1189.Phase
variable {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : ℂ}

open Grid Transport Transport.Direct
variable {A B C G W : Mask} {P F : Collection} {x : ℕ}
    {Q : Mask → Prop} [DecidablePred Q] {R : Mask → Prop} {rel : ℕ → ℕ → Prop}


def learn (M : List Col) (k : ℕ) (U : Mask) : ℕ → Collection → Trace
  | 0,P => (P,none,0)
  | n+1,P =>
    if screen (free P) M then
      let A := lowest M P U
      if A.card = k then (P,some A,1)
      else extra (learn M k U n (insert (strongest M A U) P))
    else (P,none,1)

def Reached (k x : ℕ) : Option Mask → Prop
  | none => ∀ n ∈ largestModulus k, x < n
  | some A => IsIrreducibleCoveringSet A ∧ A.card = k ∧ height A ≤ x ∧
      IsLeast (largestModulus k) (height A)

def Charged (k x : ℕ) (P F : Collection) (r : Trace) :=
  P ⊆ r.1 ∧ r.1 ⊆ short k F ∧ Reached k x r.2.1 ∧
    r.2.2 = (r.1 \ P).card + 1

theorem credit_one {t : Trace} (z : C ∉ P)
    (q : Charged k x (insert C P) F t) : Charged k x P F (extra t) := by
  obtain ⟨m,e,f,g⟩ := q
  refine ⟨(subset_insert _ _).trans m,e,f,?_⟩
  have n : C ∈ t.1 \ P := mem_sdiff.mpr ⟨m (mem_insert_self _ _),z⟩
  have s : t.1 \ insert C P = (t.1 \ P).erase C := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  rw [s] at g
  exact congrArg (· + 1) (g.trans (card_erase_add_one n))

theorem learn_ok (w : Transport.Represents k x F) (s : P ⊆ short k F)
    (l : (short k F \ P).card < n) :
    Charged k x P F (learn (stock k x) k (pool x) n P) := by
  induction n generalizing P with
  | zero => omega
  | succ n ih =>
    rw [learn]
    split
    next t =>
      dsimp only
      split
      next y =>
        obtain ⟨a,b,c⟩ := at_lowest (short_ok w s) t rfl y
        exact ⟨Subset.rfl,s,⟨a,y,b,c⟩,by simp⟩
      next y =>
        obtain ⟨g,b⟩ := newest w t rfl y
        have := reduce_card g b
        exact credit_one b (ih (insert_subset g s) (by omega))
    next t =>
      exact ⟨Subset.rfl,s,certifies (short_ok w s) (Bool.eq_false_iff.mpr t),by simp⟩

def assessRows (k x : ℕ) := learn (stock k x) k (pool x) (2^x+1) ∅

theorem rounds (w : Transport.Represents k x F) :
    (assessRows k x).1 ⊆ short k F ∧ Reached k x (assessRows k x).2.1 ∧
      (assessRows k x).2.2 = (assessRows k x).1.card + 1 := by
  have sub : short k F ⊆ (Icc 2 x).powerset := by
    intro A m
    obtain ⟨v,_,b⟩ := w.trim.1 _ (mem_filter.mp m).1
    exact mem_powerset.mpr (fun d hd => mem_Icc.mpr ⟨v.1 _ hd,b _ hd⟩)
  have size := card_le_card sub
  rw [card_powerset,Nat.card_Icc] at size
  have t : (short k F \ ∅).card < 2^x+1 := by
    rw [sdiff_empty]
    exact Nat.lt_succ_of_le (size.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨_,r⟩ := learn_ok w (empty_subset _) t
  simpa only [assessRows,sdiff_empty] using r

end Erdos1189.Row
