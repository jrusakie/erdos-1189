import Erdos1189.FirstFailure
/-! Stream the subproblems and keep just a Boolean decision.
The arithmetic conditions at a branch involve one new atom. -/
namespace Erdos1189.Grid.Stream
open Finset Fusion
variable {A B P Q L R : Demand} {a b : Atom} {c : Price} {k x n K E i m : ℕ}
    {W H U V S D : Mask} {j : Cut} {f : Need}

variable [dec : ∀ i H, Decidable (f i H)]

def seek (f : Need) [∀ i H, Decidable (f i H)] (W : Mask) (c : Price) (K E : ℕ) :
    ℕ → Demand → Demand → Bool
  | 0,_,_ => false
  | n+1,P,L =>
    if f P.card (missing W P) then true
    else
      let R := moves f W c K E P L
      decide (∃ a ∈ R, seek f W c K E n (insert a P) (shrink L R a) = true)

theorem seek_sound (l : P ⊆ L) (t : ok c K E P)
    (h : seek f W c K E n P L = true) :
    ∃ Q ⊆ L, P ⊆ Q ∧ ok c K E Q ∧ f Q.card (missing W Q) := by
  induction n generalizing P L with
  | zero => simp [seek] at h
  | succ n ih =>
    rw [seek] at h
    split at h
    next y => exact ⟨P,l,Subset.rfl,t,y⟩
    next _ =>
      obtain ⟨a,u,v⟩ := of_decide_eq_true h
      obtain ⟨Q,w,q,e⟩ := ih (reduce_pool l u) (mem_moves.mp u).2.2 v
      exact ⟨Q,w.trans (filter_subset _ _),(subset_insert _ _).trans q,e⟩

theorem seek_complete (p : Down f) (s : P ⊆ Q) (g : Q ⊆ L) (o : ok c K E Q)
    (t : f Q.card (missing W Q)) (w : Q.card < n + P.card) :
    seek f W c K E n P L = true := by
  induction n generalizing P L with
  | zero =>
    have u := card_le_card s
    omega
  | succ n ih =>
    rw [seek]
    split
    · rfl
    next y =>
      obtain ⟨a,u,i,j⟩ := advance p s g o y t
      apply decide_eq_true
      exact ⟨a,u,ih i j (by rw [card_insert_of_notMem (mem_moves.mp u).1.2]; omega)⟩

def feasible (f : Need) [∀ i H, Decidable (f i H)] (W U : Mask) (c : Price) (K E : ℕ) :=
  seek f W c K E (K+1) ∅ (stock U)

theorem feasible_atoms (p : Down f) : feasible f W U c K E = true ↔
    ∃ Q ⊆ stock U, ok c K E Q ∧ f Q.card (missing W Q) := by
  constructor
  · intro l
    obtain ⟨Q,t,_,v⟩ := seek_sound (empty_subset _) (ok_nil _ _ _) l
    exact ⟨Q,t,v⟩
  · rintro ⟨Q,s,h,l⟩
    exact seek_complete p (empty_subset _) s h l
      (by rw [card_empty,Nat.add_zero]; exact Nat.lt_succ_of_le h.2.1)

theorem feasible_choices (p : Down f) : feasible f W U c K E = true ↔
    ∃ S ⊆ U, S.card ≤ K ∧ ∃ r, Regular S r ∧ bill c S r ≤ E ∧
      f S.card (missing W (assemble S r)) := by
  rw [feasible_atoms p]
  constructor
  · rintro ⟨Q,s,h,l⟩
    obtain ⟨S,u,i,r,t,m,rfl⟩ := ok_reverse s h
    rw [assemble_card] at l
    exact ⟨S,u,i,r,t,m,l⟩
  · rintro ⟨S,s,i,r,t,m,l⟩
    obtain ⟨q,h⟩ := assemble_ok s i t m
    exact ⟨_,q,h,by rwa [assemble_card]⟩

end Erdos1189.Grid.Stream
