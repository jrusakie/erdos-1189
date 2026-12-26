import Erdos1189.FaAnswers

/-! Scan the rows of a single point until a second hit is found.
A unique hit vetoes just its own deletion. Scan points in decreasing
order, dropping vetoed flags immediately. -/
namespace Erdos1189.Fixed.Ga
open Finset Grid

abbrev Flags := Finset (Option ℕ)

def second (z : ℕ) (a : Grid.Choice) (F : Flags) (d : ℕ) : List ℕ → Flags
  | [] => F.erase (some d)
  | e :: rows => if z % e = a e then F else second z a F d rows

def seek (z : ℕ) (a : Grid.Choice) (F : Flags) : List ℕ → Flags
  | [] => ∅
  | d :: rows => if z % d = a d then second z a F d rows else seek z a F rows

def sweep (zone : ℕ → Bool) (rows : List ℕ) (a : Grid.Choice) : ℕ → Flags → Flags
  | 0, F => F
  | n+1, F =>
    if F = ∅ then ∅
    else sweep zone rows a n (if zone n then seek n a F rows else F)

def score (n : ℕ) (zone : ℕ → Bool) (S : Mask) (a : Grid.Choice) (F : Finset (Option ℕ)) :
    Finset (Option ℕ) :=
  if F = ∅ then ∅ else sweep zone (S.sort (· ≤ ·)) a n F

open scoped Classical

variable {z d : ℕ} {a : Grid.Choice} {F : Flags} {o : Option ℕ} {rows : List ℕ}

theorem mem_second (hd : d ∉ rows) :
    o ∈ second z a F d rows ↔ o ∈ F ∧
      (o ≠ some d ∨ ∃ e ∈ rows, o ≠ some e ∧ z % e = a e) := by
  induction rows with
  | nil => simp [second,and_comm]
  | cons e rows ih =>
    have ne : d ≠ e := fun eq => hd (List.mem_cons.mpr (.inl eq))
    have no : d ∉ rows := fun h => hd (List.mem_cons_of_mem _ h)
    by_cases hit : z % e = a e
    · rw [second,ite_eq_left hit]
      refine ⟨fun m => ⟨m,?_⟩,And.left⟩
      rcases eq_or_ne o (some d) with rfl | h
      · exact .inr ⟨e,List.mem_cons_self,fun h => ne (Option.some.inj h),hit⟩
      exact .inl h
    simp [second,hit,ih no]

theorem mem_seek (nd : rows.Nodup) :
    o ∈ seek z a F rows ↔ o ∈ F ∧ ∃ d ∈ rows, o ≠ some d ∧ z % d = a d := by
  induction rows with
  | nil => simp [seek]
  | cons d rows ih =>
    obtain ⟨hd,h⟩ := List.nodup_cons.mp nd
    by_cases hit : z % d = a d
    · simp [seek,hit,mem_second hd]
    simp [seek,hit,ih h]

theorem mem_sorted (S : Mask) :
    o ∈ seek z a F (S.sort (· ≤ ·)) ↔ o ∈ F ∧ ∃ d ∈ kept S o, z % d = a d := by
  simp only [mem_seek (sort_nodup _ _),kept,mem_sort,mem_filter,and_assoc]

theorem step (n : ℕ) (zone : ℕ → Bool) (S : Mask) (a : Grid.Choice) :
    Solves ((range (n+1)).filter fun z => zone z = true) S a ↔
      (zone n = true → ∃ d ∈ S, n % d = a d) ∧
      Solves ((range n).filter fun z => zone z = true) S a := by
  rw [range_add_one,filter_insert]
  cases zone n <;> simp [Solves]

theorem mem_sweep (n : ℕ) (zone : ℕ → Bool) (S : Mask) (a : Grid.Choice) (F : Flags) :
    o ∈ sweep zone (S.sort (· ≤ ·)) a n F ↔ o ∈ F ∧
      Solves ((range n).filter fun z => zone z = true) (kept S o) a := by
  induction n generalizing F with
  | zero => simp [sweep,Solves]
  | succ n ih =>
    rw [sweep,step]
    by_cases empty : F = ∅
    · simp [empty]
    cases zone n <;> simp [empty,ih,mem_sorted,and_assoc]

theorem score_eq (n : ℕ) (zone : ℕ → Bool) (S : Mask) (a : Grid.Choice)
    (F : Finset (Option ℕ)) :
    score n zone S a F = F.filter (fun o => Solves ((range n).filter
      (fun z => zone z = true)) (kept S o) a) := by
  by_cases empty : F = ∅
  · simp [score,empty]
  ext o
  rw [score,ite_eq_right empty,mem_filter,mem_sweep]

end Erdos1189.Fixed.Ga
