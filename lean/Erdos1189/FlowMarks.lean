import Erdos1189.SeekMarks
/-! Count all attempted nodes before Boolean short-circuiting. The
child intervals of legal completions are disjoint. -/
namespace Erdos1189.Grid.Stream
open Finset Fusion
variable {A B P Q L R : Demand} {a b : Atom} {c : Price} {k x n K E i m : ℕ}
    {W H U V S D : Mask} {j : Cut} {f : Need}

variable [dec : ∀ i H, Decidable (f i H)]

def cone (c : Price) (K E : ℕ) (P L : Demand) :=
  L.powerset.filter fun Q => P ⊆ Q ∧ ok c K E Q

theorem mem_cone : Q ∈ cone c K E P L ↔ Q ⊆ L ∧ P ⊆ Q ∧ ok c K E Q := by
  simp only [cone,mem_filter,mem_powerset]

theorem cone_split (R P L : Demand) (c : Price) (K E : ℕ) :
    Set.PairwiseDisjoint ↑R (fun a => cone c K E (insert a P) (shrink L R a)) := by
  intro a m b n h
  apply disjoint_left.mpr
  intro Q u v
  obtain ⟨i,s,_⟩ := mem_cone.mp u
  obtain ⟨j,t,_⟩ := mem_cone.mp v
  exact h (rank_inj (le_antisymm ((mem_filter.mp (i (t (mem_insert_self _ _)))).2 n)
    ((mem_filter.mp (j (s (mem_insert_self _ _)))).2 m)))

theorem cone_sum (w : Demand → ℕ) (s : P ⊆ L) (t : ok c K E P)
    (r : ∀ a ∈ R, a ∉ P) :
    w P + ∑ a ∈ R, ∑ Q ∈ cone c K E (insert a P) (shrink L R a), w Q ≤
      ∑ Q ∈ cone c K E P L, w Q := by
  let Z := R.biUnion fun a => cone c K E (insert a P) (shrink L R a)
  have z : Z ⊆ (cone c K E P L).erase P := by
    intro Q m
    obtain ⟨a,u,v⟩ := mem_biUnion.mp m
    obtain ⟨i,q,h⟩ := mem_cone.mp v
    exact mem_erase.mpr ⟨fun e => r a u (e ▸ q (mem_insert_self _ _)),
      mem_cone.mpr ⟨i.trans (filter_subset _ _),(subset_insert _ _).trans q,h⟩⟩
  have n : P ∉ Z := fun m => (mem_erase.mp (z m)).1 rfl
  have h : insert P Z ⊆ cone c K E P L :=
    insert_subset (mem_cone.mpr ⟨s,Subset.rfl,t⟩) (z.trans (erase_subset _ _))
  rw [←sum_biUnion (cone_split R P L c K E),← sum_insert n]
  exact sum_le_sum_of_subset h

def fee (w : Demand → ℕ) (f : Need) [∀ i H, Decidable (f i H)] (W : Mask) (c : Price) (K E : ℕ) :
    ℕ → Demand → Demand → ℕ
  | 0,_,_ => 0
  | n+1,P,L =>
    w P + if f P.card (missing W P) then 0
    else
      let R := moves f W c K E P L
      ∑ a ∈ R, fee w f W c K E n (insert a P) (shrink L R a)

theorem fee_le (w : Demand → ℕ) (s : P ⊆ L) (t : ok c K E P) :
    fee w f W c K E n P L ≤ ∑ Q ∈ cone c K E P L, w Q := by
  induction n generalizing P L with
  | zero => simp [fee]
  | succ n ih =>
    rw [fee]
    split
    · exact single_le_sum (f:=w) (fun _ _ => Nat.zero_le _)
        (mem_cone.mpr ⟨s,Subset.rfl,t⟩)
    · apply le_trans _ (cone_sum (R:=moves f W c K E P L) w s t
        (fun _ u => (mem_moves.mp u).1.2))
      apply Nat.add_le_add_left
      exact sum_le_sum fun _ m => ih (reduce_pool s m) (mem_moves.mp m).2.2

theorem single_order (A : Demand) (s : P ⊆ L) (t : ok c K E P) :
    fee (fun B => if B = A then 1 else 0) f W c K E n P L ≤ 1 := by
  refine (fee_le _ s t).trans ?_
  simp only [sum_ite_eq']
  split <;> simp

def count (c : Price) (K E : ℕ) (U : Mask) := (cone c K E ∅ (stock U)).card

theorem attempts : fee (fun _ => 1) f W c K E (K+1) ∅ (stock U) ≤ count c K E U := by
  have v := fee_le (n:=K+1) (f:=f) (W:=W) (fun _ => 1) (empty_subset (stock U)) (ok_nil c K E)
  simpa only [count,sum_const,smul_eq_mul,mul_one] using v

end Erdos1189.Grid.Stream
