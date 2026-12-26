import Erdos1189.ShellWalk

namespace Erdos1189.Shell
open Finset Filter Topology Grid Transport Direct Split Erdos1189.Dense
open scoped Classical
noncomputable section

variable {k x n m T u : ℕ} {R D A : Mask}

def endpoints (k : ℕ) (D : Mask) := D.powerset.filter fun A => k ≤ A.card
def queries (k x : ℕ) := chargeTree (fun _ => 1) k ((Hull.stockAt x).card+1) ∅ (Hull.stockAt x)

theorem pooling (e : x ≤ m) : Hull.stockAt x ⊆ smooth m := by
  intro d a
  obtain ⟨b,v⟩ := mem_filter.mp (Hull.sub x a)
  obtain ⟨l,u⟩ := mem_Icc.mp b
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,u.trans e⟩,fun p hp w => ?_⟩
  exact (v p (Nat.mem_primeFactors.mpr ⟨hp,w,by omega⟩)).trans e

theorem only_big (v : k ≤ D.card) :
    chargeTree (fun _ => 1) k n R D =
      chargeTree (fun A => if k ≤ A.card then 1 else 0) k n R D := by
  induction n generalizing R D with
  | zero => rfl
  | succ n ih =>
    rw [chargeTree,chargeTree,ite_eq_left v]
    split
    · rfl
    · split
      · rfl
      · congr 1
        exact sum_congr rfl fun _ b => ih (carve_sound b).1.2.2

theorem count_le (f : x ≤ m) (v : k ≤ (Hull.stockAt x).card) :
    queries k x ≤ (endpoints k (smooth m)).card := by
  let w (A : Mask) := if k ≤ A.card then 1 else 0
  rw [queries,only_big v]
  refine (chargeTree_le w (Hull.valid x) (empty_subset _) _ _).trans ?_
  have sub : Tiling.band ∅ (Hull.stockAt x) ⊆ (smooth m).powerset :=
    fun _ e => mem_powerset.mpr ((Tiling.mem_band.mp e).2.trans (pooling f))
  refine (sum_le_sum_of_subset (f:=w) sub).trans ?_
  simp only [w,←sum_filter,sum_const,smul_eq_mul,mul_one,endpoints,le_refl]

theorem total_le (a : 5 ≤ k) :
    expense queries k ≤ (erdos_1189.parts.ii.answer k).1 *
      (endpoints k (smooth (erdos_1189.parts.ii.answer k).1)).card := by
  simpa only [mul_one] using expense_le queries a (u:=1)
    (fun j e v => by rw [mul_one]; exact count_le e v :
      ∀ j ≤ (erdos_1189.parts.ii.answer k).1, k ≤ (Hull.stockAt j).card → queries k j * 1 ≤
        (endpoints k (smooth (erdos_1189.parts.ii.answer k).1)).card)

end
end Erdos1189.Shell
