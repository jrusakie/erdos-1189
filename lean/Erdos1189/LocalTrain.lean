import Erdos1189.OnlyShort
/-! The box evaluator. The number of rounds is exactly one plus
the number of new short generators recorded during evaluation. -/
namespace Erdos1189.Transport.Direct
open Finset Grid
variable {A B C D G M R U T : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

abbrev Trace := Collection × Option Mask × ℕ

def extra (t : Trace) : Trace := (t.1,t.2.1,t.2.2+1)

def train (k x : ℕ) : ℕ → Collection → Trace
  | 0,P => (P,none,0)
  | n+1,P =>
    if v : (survey k P (pool x)).Nonempty then
      let A := readOne (survey k P (pool x)) v
      if A.card = k then (P,some A,1)
      else extra (train k x n (insert (promote k x A) P))
    else (P,none,1)

def Terminal (k x : ℕ) (P : Collection) : Option Mask → Prop
  | none => ¬(survey k P (pool x)).Nonempty
  | some A => A ∈ survey k P (pool x) ∧ A.card = k

def Accounted (k x : ℕ) (P F : Collection) (r : Trace) :=
  P ⊆ r.1 ∧ r.1 ⊆ short k F ∧ Terminal k x r.1 r.2.1 ∧
    r.2.2 = (r.1 \ P).card + 1

theorem credit {t : Trace} (z : C ∉ P)
    (q : Accounted k x (insert C P) F t) : Accounted k x P F (extra t) := by
  obtain ⟨m,e,f,g⟩ := q
  refine ⟨(subset_insert _ _).trans m,e,f,?_⟩
  have n : C ∈ t.1 \ P := mem_sdiff.mpr ⟨m (mem_insert_self _ _),z⟩
  have s : t.1 \ insert C P = (t.1 \ P).erase C := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  rw [s] at g
  exact congrArg (· + 1) (g.trans (card_erase_add_one n))

theorem train_ok (w : Represents k x F) (s : P ⊆ short k F)
    (l : (short k F \ P).card < n) :
    Accounted k x P F (train k x n P) := by
  induction n generalizing P with
  | zero => omega
  | succ n ih =>
    rw [train]
    split
    next v =>
      dsimp only
      split
      next y => exact ⟨Subset.rfl,s,⟨(readOne_info v).1,y⟩,by simp⟩
      next y =>
        obtain ⟨g,b⟩ := survey_short w (readOne_info v).1 y
        have := reduce_card g b
        exact credit b (ih (insert_subset g s) (by omega))
    next v => exact ⟨Subset.rfl,s,v,by simp⟩

def assess (k x : ℕ) := train k x (2^x+1) ∅

theorem assess_ok (w : Represents k x F) :
    (assess k x).1 ⊆ short k F ∧ Terminal k x (assess k x).1 (assess k x).2.1 ∧
      (assess k x).2.2 = (assess k x).1.card + 1 := by
  have sub : short k F ⊆ (Icc 2 x).powerset := by
    intro A m
    obtain ⟨v,_,b⟩ := w.trim.1 _ (mem_filter.mp m).1
    exact mem_powerset.mpr (fun d hd => mem_Icc.mpr ⟨v.1 _ hd,b _ hd⟩)
  have size := card_le_card sub
  rw [card_powerset,Nat.card_Icc] at size
  have t : (short k F \ ∅).card < 2^x+1 := by
    rw [sdiff_empty]
    exact Nat.lt_succ_of_le (size.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨_,r⟩ := train_ok w (empty_subset _) t
  simpa only [assess,sdiff_empty] using r

end Erdos1189.Transport.Direct
