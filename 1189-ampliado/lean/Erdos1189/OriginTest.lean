import Erdos1189.Permission
/-! An obstruction at any depth, and the two elimination orders at full depth. -/
namespace Erdos1189.Row
open Finset Erdos1189.Span Erdos1189.Phase
variable {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : ℂ}

open Grid Transport Transport.Direct
variable {A B C G W : Mask} {P F : Collection} {x : ℕ}
    {Q : Mask → Prop} [DecidablePred Q] {R : Mask → Prop} {rel : ℕ → ℕ → Prop}


def stock (k x : ℕ) := table (pool x) k (k+1)

theorem certifies (p : Positive k P) (h : screen (free P) (table (pool x) k r) = false) :
    ∀ n ∈ largestModulus k, x < n := by
  intro n g
  by_contra! q
  obtain ⟨B,⟨⟨m,e,w⟩,s⟩,_⟩ := opportunity p g q
  have t := screen_complete (pool_labels x) (free_down P)
    ⟨B,m,e,conflicts_free.mpr s,w⟩ r
  exact Bool.false_ne_true (h.symm.trans t)

theorem lowest_spec (h : screen (free P) (stock k x) = true) :
    let A := lowest (stock k x) P (pool x)
    IsIrreducibleCoveringSet A ∧ OpenDemand k P (pool x) A ∧
      ∀ B, OpenDemand k P (pool x) B → height A ≤ height B := by
  obtain ⟨⟨m,g⟩,v,l⟩ := choose_ok (pool_labels x) (free_down P) h _
    (fun _ m => (mem_sort _).mpr m) (pairwise_sort _ (· ≥ ·))
  exact ⟨v,⟨m,conflicts_free.mp g⟩,fun B w => l.least ⟨w.1,conflicts_free.mpr w.2⟩⟩

theorem within (m : Demand k (pool x) A) : Winner k x A :=
  ⟨m.2.2,m.2.1,fun _ t => (mem_Icc.mp (mem_filter.mp (m.1 t)).1).2⟩

theorem at_lowest (p : Positive k P) (h : screen (free P) (stock k x) = true)
    (a : A = lowest (stock k x) P (pool x)) (e : A.card = k) :
    IsIrreducibleCoveringSet A ∧ height A ≤ x ∧ IsLeast (largestModulus k) (height A) := by
  subst A
  obtain ⟨v,g,l⟩ := lowest_spec h
  have b := height_le (within g.1).2.2
  refine ⟨v,b,⟨_,v,e,at_height v.1.nonempty⟩,fun n m => ?_⟩
  rcases le_total n x with t|t
  · obtain ⟨B,w,rfl⟩ := opportunity p m t
    exact l B w
  exact b.trans t

theorem strongest_basis (z : Transport.Represents k x F) (s : Demand k (pool x) A) :
    let G := strongest (stock k x) A (pool x)
    G ∈ basis F ∧ Leads G A := by
  have t : screen (toTarget A) (stock k x) = true :=
    screen_complete (pool_labels x) (target_down A)
      ⟨A,s.1,s.2.1,yes_iff.mpr (sub_leads Subset.rfl),s.2.2⟩ _
  obtain ⟨⟨m,g⟩,_,l⟩ := choose_ok (pool_labels x) (target_down A) t _
    (fun _ m => (mem_sort _).mpr m) (pairwise_sort _ (· ≤ ·))
  obtain ⟨B,c,y⟩ := z.trim.2 _ (within m)
  obtain ⟨w,o,r⟩ := z.trim.1 _ c
  have e := l.strongest ⟨⟨pool_mem (z.critical c) r,o,w⟩,yes_iff.mpr (y.trans (yes_iff.mp g))⟩
    y w.1
  rw [e] at c
  exact ⟨c,yes_iff.mp g⟩

theorem newest (z : Transport.Represents k x F) (h : screen (free P) (stock k x) = true)
    (a : A = lowest (stock k x) P (pool x)) (e : A.card ≠ k) :
    let G := strongest (stock k x) A (pool x)
    G ∈ short k F ∧ G ∉ P := by
  subst A
  obtain ⟨_,⟨m,g⟩,_⟩ := lowest_spec h
  obtain ⟨c,y⟩ := strongest_basis z m
  exact ⟨mem_filter.mpr ⟨c,y.card.trans_lt (lt_of_le_of_ne m.2.1 e)⟩,fun u => g ⟨_,u,y⟩⟩

end Erdos1189.Row
