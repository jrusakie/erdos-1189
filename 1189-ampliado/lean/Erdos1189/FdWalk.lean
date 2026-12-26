import Erdos1189.FdBudget
import Erdos1189.FaTrace

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}

variable {f : Probe}

/-! The value is obtained by increasing height. No optimality assumption
is needed for individual successful subtrees, only at the first return. -/

def attempt (f : Probe) (k x : ℕ) : Report :=
  let U := Hull.stockAt x
  if k ≤ U.card ∧ (Hull.stockAt (x-1)).card < U.card then
    let a := rootTree f k U
    (if h : a.1.Nonempty then some (readOne a.1 h) else none,a.2)
  else (none,0)

def loop (f : Probe) (k : ℕ) : ℕ → ℕ → Report
  | 0,_ => (none,0)
  | n+1,x =>
    let a := attempt f k x
    match a.1 with
    | none =>
      let r := loop f k n (x+1)
      (r.1,a.2+r.2)
    | some A => (some A,a.2)

def fixedRun (k : ℕ) : Report := if 5 ≤ k then loop scan k (3 * 2^(k-3)) 1 else (none,0)

theorem birth (z : m ∈ largestModulus k) :
    k ≤ (Hull.stockAt m).card ∧ (Hull.stockAt (m-1)).card < (Hull.stockAt m).card := by
  obtain ⟨A,h,c,e⟩ := z
  have v := Hull.covers h e.2
  refine ⟨c.ge.trans (card_le_card v),card_lt_card ⟨pool_mono (Nat.sub_le m 1),?_⟩⟩
  intro s
  have r := (mem_Icc.mp (mem_filter.mp (s (v e.1))).1).2
  have g := h.1.1 _ e.1
  omega

theorem done_at (t : FixedTest f) (l : 5 ≤ k) (v : m ∈ largestModulus k) :
    (attempt f k m).1 ≠ none := by
  have u := birth v
  obtain ⟨A,h,c,e⟩ := v
  have g : (rootTree f k (Hull.stockAt m)).1.Nonempty :=
    tree_complete t l (Hull.valid m) (Nat.lt_succ_self _) h c (empty_subset _) (Hull.covers h e.2)
  simp only [attempt,ite_eq_left u,dite_eq_left g]
  exact Option.some_ne_none _

theorem attempt_ok (t : FixedTest f) (l : 5 ≤ k) (w : (attempt f k x).1 = some A) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ height A ≤ x := by
  simp only [attempt] at w
  split at w
  next c =>
    split at w
    next v =>
      obtain rfl := Option.some.inj w
      obtain ⟨g,i,d⟩ := tree_sound t l (Hull.valid x) c.1 (readOne_info v).1
      exact ⟨g,i,height_le fun _ a => (mem_Icc.mp (mem_filter.mp (d a)).1).2⟩
    · contradiction
  · contradiction

theorem loop_ok (t : FixedTest f) (l : 5 ≤ k) (v : IsLeast (largestModulus k) m)
    (s : x ≤ m) (p : m < x+n) :
    ∃ A, (loop f k n x).1 = some A ∧ IsIrreducibleCoveringSet A ∧ A.card = k ∧ height A = m := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [loop]
    dsimp only
    split
    next z =>
      have lt : x < m := s.lt_of_ne (by rintro rfl; exact done_at t l v.1 z)
      exact ih lt (by omega)
    next A z =>
      obtain ⟨w,c,r⟩ := attempt_ok t l z
      have g := v.2 (show height A ∈ largestModulus k from ⟨A,w,c,at_height w.1.nonempty⟩)
      exact ⟨A,rfl,w,c,le_antisymm (r.trans s) g⟩

theorem fixed_returns (l : 5 ≤ k) :
    ∃ A, (fixedRun k).1 = some A ∧ IsIrreducibleCoveringSet A ∧ A.card = k ∧
      IsLeast (largestModulus k) (height A) ∧ height A = (erdos_1189.parts.ii.answer k).1 := by
  have a := Dense.answer_least l
  have z := (sharp_maximum k l).2 a.1
  obtain ⟨A,b,t,c,y⟩ := loop_ok scan_ok l a (show 1 ≤ _ from le_trans (by omega) (size_lower a.1))
    (show _ < 1+3*2^(k-3) by omega)
  rw [fixedRun,ite_eq_left l]
  exact ⟨_,b,t,c,y.symm ▸ a,y⟩

end
end Erdos1189.Fixed
