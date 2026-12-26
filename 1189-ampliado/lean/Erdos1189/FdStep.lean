import Erdos1189.FdFall

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}

variable {f : Probe}

def front (k : ℕ) (D : Mask) := D ∩ Icc 2 (cutoff k)

def node (f : Probe) (k : ℕ) (D : Mask) : Report :=
  if edge k < D.card then (some D,0)
  else if none ∈ f k (front k D) then (some (front k D),{front k D})
  else
    let s := fall f k (D.card+1-k) D
    (if s.1 = some D ∧ k < D.card then none else s.1, front k D ::ₘ s.2)

theorem cutoff_lt (l : 5 ≤ k) : cutoff k < k := Nat.log_lt_self 2 (by omega)

theorem front_lt (l : 5 ≤ k) : (front k D).card < k :=
  lt_of_le_of_lt (low_card inter_subset_right) (cutoff_lt l)

theorem node_size (f : Probe) (k : ℕ) (D : Mask) (h : k ≤ D.card) :
    (node f k D).2.card ≤ D.card+2-k := by
  simp only [node]
  split
  · simp
  · split
    · simp only [Multiset.card_singleton]
      omega
    · simp only [Multiset.card_cons]
      have := fall_size f k (D.card+1-k) D
      omega

theorem node_inside (h : A ∈ (node f k D).2) :
    A ⊆ D ∧ A.card ≤ edge k := by
  simp only [node] at h
  split at h
  · simp at h
  next b =>
    have u (A : Mask) (s : A ⊆ D) : A ⊆ D ∧ A.card ≤ edge k :=
      ⟨s,(card_le_card s).trans (not_lt.mp b)⟩
    split at h
    · obtain rfl := Multiset.mem_singleton.mp h
      exact u _ inter_subset_left
    · rcases Multiset.mem_cons.mp h with e|m
      · subst A
        exact u _ inter_subset_left
      · exact u _ (fall_inside m)

theorem first_probe (t : FixedTest f) (v : ∀ i ∈ D, 1 < i) (h : k ≤ D.card) :
    ((fall f k (D.card+1-k) D).1 = none ↔ ¬ IsCoveringSet D) ∧
    ∀ A, (fall f k (D.card+1-k) D).1 = some A →
      A ⊆ D ∧ IsCoveringSet A ∧ (k ≤ A.card → IsIrreducibleCoveringSet A) :=
  fall_spec t v (by omega) (by intro; omega)

theorem node_some (t : FixedTest f) (l : 5 ≤ k) (v : ∀ i ∈ D, 1 < i) (h : k ≤ D.card)
    (z : (node f k D).1 = some G) :
    G ⊆ D ∧ (G.card = k → IsIrreducibleCoveringSet G) ∧ (G.card < k → IsCoveringSet G) := by
  simp only [node] at z
  split at z
  next c =>
    obtain rfl := Option.some.inj z
    unfold edge at c
    exact ⟨Subset.rfl,fun _ => by omega,fun _ => by omega⟩
  · split at z
    next c =>
      obtain rfl := Option.some.inj z
      exact ⟨inter_subset_left,fun y => ((front_lt (D:=D) l).ne y).elim,
        fun _ => (t _ _ (fun i a => v i (mem_inter.mp a).1)).1.mp c⟩
    · split at z
      · contradiction
      obtain ⟨s,w,e⟩ := (first_probe t v h).2 G z
      exact ⟨s,fun y => e y.ge,fun _ => w⟩

theorem node_found (t : FixedTest f) (w : IsIrreducibleCoveringSet A) (s : A ⊆ D)
    (c : A.card = k) (v : ∀ i ∈ D, 1 < i) :
    (node f k D).1 ≠ none := by
  obtain ⟨a,b⟩ := first_probe t v (c.ge.trans (card_le_card s))
  have g := extend_cover w.1 v s
  simp only [node]
  split
  · simp
  · split
    · simp
    · split
      next u =>
        exact ((b _ u.1).2.2 u.2.le).2 A
          ⟨s,fun z => u.2.not_ge ((card_le_card z).trans c.le)⟩ w.1 |>.elim
      exact fun r => a.mp r g

end
end Erdos1189.Fixed
