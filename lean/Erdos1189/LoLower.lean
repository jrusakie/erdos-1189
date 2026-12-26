import Erdos1189.LoSearch

/-! A selected list of cardinality k was actually scanned. The last
unscanned erasure of a descent can have at most k-1 rows. -/
namespace Erdos1189.Sieved.Meter.Outer
open Finset Grid Transport Direct Split Tiling Shell Fixed

variable (f : ℕ → Mask → Tally) {k x n : ℕ} {R D A : Mask}

private theorem fall_seen (c : A.card = k) (t : D.card+1 ≤ k+n) :
    (fall f k n D).1.1.1 = some A → (f k A).2 ≤ (fall f k n D).2 := by
  induction n generalizing D with
  | zero =>
    simp only [fall]
    intro h
    obtain rfl := Option.some.inj h
    omega
  | succ n ih =>
    rw [fall]
    dsimp only
    split
    · split
      next b =>
        have m := (mem_filter.mp (min'_mem _ b)).1
        have u := card_pos.mpr ⟨_,m⟩
        intro h
        refine (ih ?_ h).trans (Nat.le_add_left _ _)
        rw [card_erase_of_mem m]
        omega
      · intro h
        obtain rfl := Option.some.inj h
        exact le_rfl
    · simp

private theorem gate_seen (c : A.card = k) :
    (gate f k D).1.1.1 = some A → (f k A).2 ≤ (gate f k D).2 := by
  rw [gate]
  dsimp only
  split
  next b =>
    intro h
    obtain rfl := Option.some.inj h
    unfold Fixed.edge at b
    omega
  · split
    · intro h
      rw [←Option.some.inj h]
    · dsimp only
      split
      · simp
      · intro h
        exact (fall_seen f c (by omega) h).trans (Nat.le_add_left _ _)

attribute [local irreducible] gate gather3 travel runAt go Gb.select

private theorem gathered {T : Finset Rect} {next : Rect → Line}
    (h : A ∈ (gather3 T next).1.1.1) :
    ∃ r ∈ T, A ∈ (next r).1.1.1 ∧ (next r).2 ≤ (gather3 T next).2 := by
  rw [gather3_first,Pruned.gather2_first] at h
  obtain ⟨r,u,v⟩ := gather_some h
  refine ⟨r,u,v,?_⟩
  rw [gather3_cost]
  exact single_le_sum (f:=fun r => (next r).2) (fun _ _ => Nat.zero_le _) u

private theorem travel_seen (c : A.card = k) :
    A ∈ (travel f k n R D).1.1.1 → (f k A).2 ≤ (travel f k n R D).2 := by
  induction n generalizing R D with
  | zero => simp [travel]
  | succ n ih =>
    rw [travel]
    dsimp only
    split
    · simp
    next G z =>
      split
      · intro h
        obtain rfl := mem_singleton.mp h
        exact gate_seen f c z
      · intro h
        obtain ⟨r,_,m,p⟩ := gathered h
        exact ((ih m).trans p).trans (Nat.le_add_left _ _)

private theorem runAt_seen (c : A.card = k) :
    (runAt f k x).1.1.1 = some A → (f k A).2 ≤ (runAt f k x).2 := by
  rw [runAt]
  dsimp only
  split
  · intro h
    obtain ⟨r,_,m,p⟩ := gathered (chosen h)
    exact (travel_seen f c m).trans p
  · simp

private theorem go_seen (c : A.card = k) :
    (go f k n x).1.1.1 = some A → (f k A).2 ≤ (go f k n x).2 := by
  induction n generalizing x with
  | zero => simp [go]
  | succ n ih =>
    rw [go]
    dsimp only
    split
    · intro h
      exact (ih h).trans (Nat.le_add_left _ _)
    next G z =>
      intro h
      obtain rfl := Option.some.inj h
      exact runAt_seen f c z

/-- A structural lower bound. It needs no correctness assumption on the
votes, but accepts the same certificate as the upper bound. -/
theorem search_visited (_e : (fun k D => (f k D).1) = Fixed.Gc.test) {k : ℕ} (l : 5 ≤ k) {A : Mask}
    (h : (search f k).1.1.1 = some A) (c : A.card = k) :
    (f k A).2 ≤ (search f k).2 := by
  rw [search,ite_eq_left l] at h ⊢
  exact go_seen f c h

end Erdos1189.Sieved.Meter.Outer
