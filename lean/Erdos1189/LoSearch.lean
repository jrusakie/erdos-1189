import Erdos1189.LoTravel

/-! The three counts share a single walk, including failed heights. -/
namespace Erdos1189.Sieved.Meter.Outer
open Finset Grid Transport Direct Split Tiling Shell Fixed

variable (f : ℕ → Mask → Tally)

def runAt (k x : ℕ) : Pruned.Summary × ℕ :=
  let U := Hull.stockAt x
  if k ≤ U.card ∧ x ∈ U then
    let p := gather3 (starts k x U) fun r => travel f k (U.card+1) r.1 r.2
    (((Gb.select p.1.1.1,1 + 2^(front k U).card + p.1.1.2),p.1.2),p.2)
  else (((none,1),0),0)

def go (k : ℕ) : ℕ → ℕ → Pruned.Summary × ℕ
  | 0,_ => (((none,0),0),0)
  | n+1,x =>
    let a := runAt f k x
    match a.1.1.1 with
    | none =>
      let r := go k n (x+1)
      (((r.1.1.1,a.1.1.2+r.1.1.2),a.1.2+r.1.2),a.2+r.2)
    | some A => (((some A,a.1.1.2),a.1.2),a.2)

def search (k : ℕ) : Pruned.Summary × ℕ :=
  if 5 ≤ k then go f k (3 * 2^(k-3)) 1 else (((none,0),0),0)

attribute [local irreducible] gather3 travel runAt go Pruned.gather2 Pruned.travel
  Pruned.runAt Pruned.go Gb.select

theorem runAt_eq (k x : ℕ) :
    (runAt f k x).1 = Pruned.runAt (fun k D => (f k D).1) k x := by
  simp only [runAt,Pruned.runAt]
  split
  · simp only [gather3_first,travel_eq]
  · rfl

theorem go_eq (k n x : ℕ) :
    (go f k n x).1 = Pruned.go (fun k D => (f k D).1) k n x := by
  induction n generalizing x with
  | zero => simp [go,Pruned.go]
  | succ n ih =>
    rw [go,Pruned.go]
    dsimp only
    rw [runAt_eq]
    cases (Pruned.runAt (fun k D => (f k D).1) k x).1.1
    · simp only [ih]
    · rfl

theorem search_eq (e : (fun k D => (f k D).1) = Fixed.Gc.test) (k : ℕ) :
    (search f k).1 = Pruned.search k := by
  rw [search,Pruned.search,Rapid.test_eq]
  split
  · rw [go_eq,e]
  · rfl


variable {k x n v B : ℕ}

theorem runAt_bound (s : Hull.stockAt x ⊆ finalStock k)
    (g : ∀ A ⊆ finalStock k, A.card ≤ Fixed.edge k → (f k A).2 * v ≤ B) :
    (runAt f k x).2 * v ≤ (runAt f k x).1.1.2 * B := by
  rw [runAt]
  dsimp only
  split
  · dsimp only
    refine le_trans ?_ (Nat.mul_le_mul_right B (Nat.le_add_left _ _))
    exact gather3_bound (fun _ m =>
      travel_bound f ((start_sub m).2.trans s) (start_good m).1.2.2 g)
  · simp

theorem go_bound (e : (fun k D => (f k D).1) = Fixed.Gc.test) (l : 5 ≤ k)
    (s : x ≤ (erdos_1189.parts.ii.answer k).1)
    (g : ∀ A ⊆ finalStock k, A.card ≤ Fixed.edge k → (f k A).2 * v ≤ B) :
    (go f k n x).2 * v ≤ (go f k n x).1.1.2 * B := by
  induction n generalizing x with
  | zero => simp [go]
  | succ n ih =>
    have a := runAt_bound f (pool_mono s) g
    rw [go]
    dsimp only
    split
    next z =>
      rw [runAt_eq,e] at z
      have t : x < (erdos_1189.parts.ii.answer k).1 := s.lt_of_ne (by
        intro h
        rw [h] at z
        exact trial_full Gc.test_ok l (Dense.answer_least l).1
          ((Pruned.run_le Gc.test_ok l).1.symm.trans z))
      dsimp only
      rw [add_mul,add_mul]
      exact Nat.add_le_add a (ih t)
    · exact a

theorem search_bound (e : (fun k D => (f k D).1) = Fixed.Gc.test)
    {k v B : ℕ} (l : 5 ≤ k)
    (g : ∀ D ⊆ Fixed.finalStock k, D.card ≤ Fixed.edge k → (f k D).2 * v ≤ B) :
    (search f k).2 * v ≤ (Pruned.search k).1.2 * B := by
  rw [←search_eq f e,search,ite_eq_left l]
  exact go_bound f e l (le_trans (by omega) (Grid.size_lower (Dense.answer_least l).1)) g

end Erdos1189.Sieved.Meter.Outer
