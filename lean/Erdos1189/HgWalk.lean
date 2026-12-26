import Erdos1189.HgRoot
import Erdos1189.HgTree
import Erdos1189.GbStream

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! The second component also charges the choice of a small part,
including rejected choices, and one unit per visited height. -/
abbrev Record := Option Mask × ℕ

def trial (f : Probe) (k x : ℕ) : Record :=
  let U := Hull.stockAt x
  if k ≤ U.card ∧ x ∈ U then
    let p := gather (starts k x U) fun B => visit f k (U.card+1) B.1 B.2
    (Gb.select p.1,1 + 2^(front k U).card + p.2)
  else (none,1)

def climb (f : Probe) (k : ℕ) : ℕ → ℕ → Record
  | 0,_ => (none,0)
  | n+1,x =>
    let a := trial f k x
    match a.1 with
    | none =>
      let r := climb f k n (x+1)
      (r.1,a.2+r.2)
    | some A => (some A,a.2)

theorem chosen {T : Collection} (w : Gb.select T = some A) : A ∈ T := by
  rw [Gb.select] at w
  split at w
  next v =>
    rw [← Option.some.inj w]
    exact (readOne_info v).1
  · contradiction

attribute [local irreducible] gather visit Gb.select

theorem trial_ok (t : FixedTest f) (l : 5 ≤ k) (w : (trial f k x).1 = some A) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ height A ≤ x := by
  simp only [trial] at w
  split at w
  · dsimp only at w
    have ch := chosen w
    obtain ⟨B,h,a⟩ := gather_some ch
    have u := (start_sub h).2
    obtain ⟨g,i,d⟩ := visit_ok t l (fun _ m => Hull.valid _ _ (u m)) (start_good h) a
    exact ⟨g,i,height_le fun _ m => (mem_Icc.mp (mem_filter.mp (u (d m))).1).2⟩
  · contradiction

theorem trial_full (t : FixedTest f) (l : 5 ≤ k) (v : x ∈ largestModulus k) :
    (trial f k x).1 ≠ none := by
  obtain ⟨A,h,c,e⟩ := v
  have s := Hull.covers h e.2
  have y : k ≤ (Hull.stockAt x).card ∧ x ∈ Hull.stockAt x :=
    ⟨c.ge.trans (card_le_card s),s e.1⟩
  simp only [trial,ite_eq_left y,Gb.select]
  split
  · exact Option.some_ne_none _
  next g =>
    obtain ⟨B,m,u⟩ := start_choose h c e.1 s
    have d := (start_sub m).2
    refine (g (gather_exists m ?_)).elim
    exact visit_full t l (fun _ a => Hull.valid _ _ (d a))
      (Nat.lt_succ_of_le (card_le_card d)) h c (mem_band.mp u).1 (mem_band.mp u).2

theorem climb_ok (t : FixedTest f) (l : 5 ≤ k) (v : IsLeast (largestModulus k) m)
    (s : x ≤ m) (p : m < x+n) :
    ∃ A, (climb f k n x).1 = some A ∧ IsIrreducibleCoveringSet A ∧
      A.card = k ∧ height A = m := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [climb]
    dsimp only
    split
    next z =>
      have lt : x < m := s.lt_of_ne (by rintro rfl; exact trial_full t l v.1 z)
      exact ih lt (by omega)
    next A z =>
      obtain ⟨w,c,r⟩ := trial_ok t l z
      have g := v.2 (show height A ∈ largestModulus k from ⟨A,w,c,at_height w.1.nonempty⟩)
      exact ⟨A,rfl,w,c,le_antisymm (r.trans s) g⟩

end Erdos1189.Sieved
