import Erdos1189.LvTravel

/-! The proof-only multiset follows the actual sequence of heights.
Both counters include every occurrence in every unsuccessful height. -/
namespace Erdos1189.Sieved.Meter.Census
open Finset Grid Fixed Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

def heightCalls (k x : ℕ) : Multiset Mask :=
  let U := Hull.stockAt x
  if k ≤ U.card ∧ x ∈ U then
    ∑ B ∈ starts k x U, branchCalls k (U.card+1) B.1 B.2
  else 0

def walkCalls (k : ℕ) : ℕ → ℕ → Multiset Mask
  | 0,_ => 0
  | n+1,x =>
    match (Pruned.runAt Gc.test k x).1.1 with
    | none => heightCalls k x + walkCalls k n (x+1)
    | some _ => heightCalls k x

noncomputable def calls (k : ℕ) : Multiset Mask :=
  if 5 ≤ k then walkCalls k (3 * 2^(k-3)) 1 else 0

attribute [local irreducible] heightCalls walkCalls branchCalls Pruned.gather2 Pruned.travel
  Pruned.runAt Pruned.go Outer.gather3 Outer.travel Outer.runAt Outer.go Gb.select

variable {k n x : ℕ}

theorem height_exact (l : 5 ≤ k) (s : Hull.stockAt x ⊆ finalStock k) :
    Exact k (heightCalls k x) (Pruned.runAt Gc.test k x).2 (Outer.runAt Meter.test k x).2 := by
  rw [heightCalls,Pruned.runAt,Outer.runAt]
  dsimp only
  split
  · simp only [Pruned.gather2_count,Outer.gather3_cost]
    exact Exact.sum fun _ m => branch_exact l ((start_sub m).2.trans s) (start_good m).1.2.2
  · exact nil_exact k

theorem walk_exact (l : 5 ≤ k) (s : x ≤ (erdos_1189.parts.ii.answer k).1) :
    Exact k (walkCalls k n x) (Pruned.go Gc.test k n x).2 (Outer.go Meter.test k n x).2 := by
  induction n generalizing x with
  | zero =>
    rw [walkCalls,Pruned.go,Outer.go]
    exact nil_exact k
  | succ n ih =>
    have a := height_exact l (pool_mono s)
    rw [walkCalls,Pruned.go,Outer.go]
    dsimp only
    rw [Outer.runAt_eq,Meter.test_votes]
    cases z : (Pruned.runAt Gc.test k x).1.1 with
    | none =>
      have t : x < (erdos_1189.parts.ii.answer k).1 := s.lt_of_ne (by
        intro h
        rw [h] at z
        exact trial_full Gc.test_ok l (Dense.answer_least l).1
          ((Pruned.run_le Gc.test_ok l).1.symm.trans z))
      exact a.add (ih t)
    | some _ => exact a

theorem calls_exact (l : 5 ≤ k) :
    Exact k (calls k) (Meter.search k).1.2 (Meter.search k).2 := by
  rw [Meter.same,Pruned.search,ite_eq_left l,Rapid.test_eq,Meter.search,Outer.search,
    ite_eq_left l,calls,ite_eq_left l]
  exact walk_exact l (le_trans (by omega) (Grid.size_lower (Dense.answer_least l).1))

theorem paid (l : 5 ≤ k) :
    Pruned.denials k (calls k) = (Meter.search k).1.2 :=
  (calls_exact l).1

theorem mark_sum (l : 5 ≤ k) :
    ((calls k).map (fun D => (Meter.test k D).2)).sum = (Meter.search k).2 :=
  (calls_exact l).2.1

theorem inside {D : Mask} (l : 5 ≤ k) (h : D ∈ calls k) (s : k ≤ D.card) :
    D ⊆ finalStock k ∧ ¬ IsCoveringSet (front k D) :=
  (calls_exact l).2.2 D h s

end
end Erdos1189.Sieved.Meter.Census
