import Erdos1189.FdStep

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}

variable {f : Probe}

/-! A pair keeps the successful support, if any, and the complete
multiset of scanned lists. The recursion visits every retained interval.
An implementation may stop early upon success. -/

abbrev Outcome := Collection × Multiset Mask

def tree (f : Probe) (k : ℕ) : ℕ → Mask → Mask → Outcome
  | 0,_,_ => (∅,0)
  | n+1,R,D =>
    let z := node f k D
    match z.1 with
    | none => (∅,z.2)
    | some G =>
      if G.card = k then ({G},z.2)
      else
        let rows := zones k G R D
        let children := fun B : Rect => tree f k n B.1 B.2
        (best (rows.biUnion fun B => (children B).1),
           z.2 + ∑ B ∈ rows, (children B).2)

theorem tree_sound (t : FixedTest f) (l : 5 ≤ k) (v : ∀ i ∈ D, 1 < i) (h : k ≤ D.card)
    (e : A ∈ (tree f k n R D).1) : IsIrreducibleCoveringSet A ∧ A.card = k ∧ A ⊆ D := by
  induction n generalizing D R with
  | zero => simp [tree] at e
  | succ n ih =>
    rw [tree] at e
    dsimp only at e
    split at e
    · simp at e
    next G z =>
      obtain ⟨s,a,_⟩ := node_some t l v h z
      split at e
      next c =>
        obtain rfl := mem_singleton.mp e
        exact ⟨a c,c,s⟩
      · obtain ⟨B,b,i⟩ := mem_biUnion.mp (best_OK e).1
        obtain ⟨w,c,r⟩ := ih (fun _ m => v _ (zone_inside b m)) (carve_sound b).1.2.2 i
        exact ⟨w,c,r.trans (zone_inside b)⟩

theorem tree_complete (t : FixedTest f) (l : 5 ≤ k) (v : ∀ i ∈ D, 1 < i)
    (u : D.card < n) (w : IsIrreducibleCoveringSet A)
    (c : A.card = k) (r : R ⊆ A) (s : A ⊆ D) :
    (tree f k n R D).1.Nonempty := by
  induction n generalizing D R with
  | zero => omega
  | succ n ih =>
    rw [tree]
    dsimp only
    split
    next z => exact (node_found t w s c v z).elim
    next G z =>
      obtain ⟨d,_,a⟩ := node_some t l v (c.ge.trans (card_le_card s)) z
      split
      · exact singleton_nonempty _
      next e =>
        have r' : ¬Leads G A := by
          intro h
          have b : G.card < k := lt_of_le_of_ne (h.card.trans c.le) e
          exact e ((same_degree h w (a b)).trans c)
        obtain ⟨B,b,i,j⟩ := zone_full c r s r'
        have small := card_lt_card (zone_tight (sub_leads d) b)
        obtain ⟨Y,y⟩ := ih (fun _ m => v _ (zone_inside b m)) (by omega) i j
        have p : Y ∈ (zones k G R D).biUnion (fun H =>
            (tree f k n H.1 H.2).1) := mem_biUnion.mpr ⟨B,b,y⟩
        obtain ⟨C,g,_⟩ := best_exists p
        exact ⟨C,g⟩

theorem tree_inside (h : A ∈ (tree f k n R D).2) : A ⊆ D ∧ A.card ≤ edge k := by
  induction n generalizing D R with
  | zero => simp [tree] at h
  | succ n ih =>
    rw [tree] at h
    dsimp only at h
    split at h
    · exact node_inside h
    · split at h
      · exact node_inside h
      · rcases Multiset.mem_add.mp h with e|e
        · exact node_inside e
        obtain ⟨B,t,a⟩ := Multiset.mem_sum.mp e
        obtain ⟨s,g⟩ := ih a
        exact ⟨s.trans (zone_inside t),g⟩

end
end Erdos1189.Fixed
