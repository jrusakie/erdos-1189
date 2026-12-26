import Erdos1189.FpLocal

/-! The charged traversal returns exactly the same outcome, including
the multiset of scans. The count is additive over all child zones. -/
namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}
variable {f : Probe}

namespace Fp

def countedTree (f : Probe) (k : ℕ) : ℕ → Mask → Mask → Outcome × ℕ
  | 0,_,_ => ((∅,0),0)
  | n+1,R,D =>
    let z := node f k D
    match z.1 with
    | none => ((∅,z.2),0)
    | some G =>
      if G.card = k then (({G},z.2),0)
      else
        let v := charged k G (D.card+1) R D
        let child := fun B : Rect => countedTree f k n B.1 B.2
        ((best (v.1.biUnion fun B => (child B).1.1),
          z.2 + ∑ B ∈ v.1, (child B).1.2),
          v.2 + ∑ B ∈ v.1, (child B).2)

theorem countedTree_eq (f : Probe) (k n : ℕ) (R D : Mask) :
    (countedTree f k n R D).1 = tree f k n R D := by
  induction n generalizing R D with
  | zero => rfl
  | succ n ih =>
    rw [countedTree,tree]
    dsimp only
    cases (node f k D).1 with
    | none => rfl
    | some G =>
      by_cases h : G.card = k <;> simp only [h,↓reduceIte,same_zones,ih]

theorem tree_pay (p : Short q b) (e : b ≤ cutoff k) (t : FixedTest f)
    (l : 5 ≤ k) (v : ∀ i ∈ U, 1 < i) (s : D ⊆ U) (u : strong k q b U D)
    (R : Mask) (n : ℕ) :
    (countedTree f k n R D).2 ≤ credit k q b U R D := by
  induction n generalizing R D with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [countedTree]
    dsimp only
    split
    · exact Nat.zero_le _
    next G z =>
      split
      · exact Nat.zero_le _
      · have d : ∀ i ∈ D, 1 < i := fun i r => v i (s r)
        have h := (node_some t l d u.1 z).1
        have a := policy_node p e t d u.1 z
        simp only [same_zones]
        apply le_trans _ (zones_pay a u d h R)
        exact Nat.add_le_add_left (sum_le_sum fun B c =>
          ih ((zone_inside c).trans s) (strong_child p e t v s u z c) B.1) _

theorem credit_root (h : k ≤ U.card) :
    credit k q b U ∅ U ≤ 8 * cap k q b U := by
  let V := reserve k q b U ∅ U
  let C := U.powerset.filter (possible k q b U)
  have out : U ∉ V := fun t => (mem_reserve.mp t).1.1 rfl
  have sub : insert U V ⊆ C := by
    refine insert_subset (mem_filter.mpr
      ⟨mem_powerset.mpr Subset.rfl,(self_strong q b h).implies⟩) ?_
    intro A a
    obtain ⟨⟨_,_,u⟩,s⟩ := mem_reserve.mp a
    exact mem_filter.mpr ⟨mem_powerset.mpr u,s⟩
  have c := card_le_card sub
  rw [card_insert_of_notMem out] at c
  have d : C.card ≤ cap k q b U := by
    calc
      _ = ∑ _A ∈ C, 1 := by rw [sum_const,smul_eq_mul,mul_one]
      _ ≤ _ := sum_le_sum fun A t => by have := (mem_filter.mp t).2.1; omega
  change 3 + 8*V.card ≤ _
  omega

theorem root_pay (p : Short q b) (e : b ≤ cutoff k) (t : FixedTest f)
    (l : 5 ≤ k) (v : ∀ i ∈ U, 1 < i) (h : k ≤ U.card) :
    (countedTree f k (U.card+1) ∅ U).2 ≤ 8 * cap k q b U :=
  (tree_pay p e t l v Subset.rfl (self_strong q b h) ∅ _).trans (credit_root h)

end Fp

end
end Erdos1189.Fixed
