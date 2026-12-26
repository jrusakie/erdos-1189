import Erdos1189.LoGather

/-! The intersection with the pivot permissions precedes image formation.
A rejected pivot incurs its ordinary charge but no additional scan. -/
namespace Erdos1189.Sieved.Meter.Outer
open Finset Grid Transport Direct Split Tiling Shell Fixed

variable (f : ℕ → Mask → Tally)

def travel (k : ℕ) : ℕ → Mask → Mask → Line
  | 0,_,_ => (((∅,0),0),0)
  | n+1,R,D =>
    let z := gate f k D
    let a := z.1.1.2.card + 1
    match z.1.1.1 with
    | none => (((∅,a),z.1.2.2),z.2)
    | some G =>
      if G.card = k then ((({G},a),z.1.2.2),z.2)
      else
        let P := pivots k G R D ∩ z.1.2.1
        let F := (P.image (branch G R D)).filter (admitted k)
        let pay := gather3 F fun r => travel k n r.1 r.2
        (((pay.1.1.1,a + (P.card - F.card) + pay.1.1.2),z.1.2.2+pay.1.2),z.2+pay.2)

attribute [local irreducible] gate gather3 travel Pruned.gate Pruned.gather2 Pruned.travel

theorem travel_eq (k n : ℕ) (R D : Mask) :
    (travel f k n R D).1 = Pruned.travel (fun k D => (f k D).1) k n R D := by
  induction n generalizing D R with
  | zero => simp [travel,Pruned.travel]
  | succ n ih =>
    rw [travel,Pruned.travel]
    dsimp only
    rw [gate_eq]
    cases (Pruned.gate (fun k D => (f k D).1) k D).1.1 with
    | none => rfl
    | some G =>
      dsimp only
      split
      · rfl
      · simp only [gather3_first,ih]

variable {k n v B : ℕ} {R D : Mask}

theorem travel_bound (s : D ⊆ finalStock k) (t : k ≤ D.card)
    (g : ∀ A ⊆ finalStock k, A.card ≤ Fixed.edge k → (f k A).2 * v ≤ B) :
    (travel f k n R D).2 * v ≤ (travel f k n R D).1.1.2 * B := by
  induction n generalizing D R with
  | zero => simp [travel]
  | succ n ih =>
    have a := (gate_bound f s t g).trans (Nat.mul_le_mul_right B (Nat.le_succ _))
    rw [travel]
    dsimp only
    split
    · exact a
    next G =>
      split
      · exact a
      · dsimp only
        rw [add_mul,add_mul (_ + (_ - _))]
        refine Nat.add_le_add (a.trans (Nat.mul_le_mul_right B (Nat.le_add_right _ _)))
          (gather3_bound (fun r hr => ?_))
        obtain ⟨i,p⟩ := mem_filter.mp hr
        obtain ⟨d,_,rfl⟩ := mem_image.mp i
        exact ih (((shrink _).trans (erase_subset _ _)).trans s) p.2.2

end Erdos1189.Sieved.Meter.Outer
