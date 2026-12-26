import Erdos1189.LoGate

/-! Charge each occurrence in a report and keep all repeated charges
when collecting sibling results. -/
namespace Erdos1189.Sieved.Meter.Outer
open Finset Grid Transport Direct Split Tiling Shell Fixed

variable {k v B : ℕ} {D : Mask}

private theorem sum_bound (L : Multiset Mask) (pay : Mask → ℕ)
    (h : ∀ A ∈ L, pay A * v ≤ B) :
    (L.map pay).sum * v ≤ L.card * B := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons A L ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,add_mul,add_mul,one_mul,
      add_comm (L.card * B)]
    exact Nat.add_le_add (h A (Multiset.mem_cons_self ..))
      (ih (fun _ m => h _ (Multiset.mem_cons_of_mem m)))

theorem gate_bound (f : ℕ → Mask → Tally) (s : D ⊆ finalStock k) (t : k ≤ D.card)
    (g : ∀ A ⊆ finalStock k, A.card ≤ Fixed.edge k → (f k A).2 * v ≤ B) :
    (gate f k D).2 * v ≤ (gate f k D).1.1.2.card * B := by
  rw [gate_cost,gate_eq,Pruned.gate_eq t]
  refine sum_bound _ _ (fun A h => ?_)
  obtain ⟨a,b⟩ := node_inside h
  exact g A (a.trans s) b

abbrev Line := Pruned.Detail × ℕ

def gather3 (T : Finset Rect) (next : Rect → Line) : Line :=
  let L := T.val.map next
  let M := L.map Prod.fst
  let N := M.map Prod.fst
  (((best (N.bind fun p => p.1.val).toFinset, (N.map Prod.snd).sum),
    (M.map Prod.snd).sum), (L.map Prod.snd).sum)

theorem gather3_first (T : Finset Rect) (next : Rect → Line) :
    (gather3 T next).1 = Pruned.gather2 T (fun r => (next r).1) := by
  simp only [gather3,Pruned.gather2,Multiset.map_map]
  rfl

theorem gather3_cost (T : Finset Rect) (next : Rect → Line) :
    (gather3 T next).2 = ∑ r ∈ T, (next r).2 := by
  simp only [gather3,Multiset.map_map]
  rfl

theorem gather3_bound {T : Finset Rect} {next : Rect → Line}
    (h : ∀ r ∈ T, (next r).2 * v ≤ (next r).1.1.2 * B) :
    (gather3 T next).2 * v ≤ (gather3 T next).1.1.2 * B := by
  rw [gather3_cost,gather3_first,Pruned.gather2_first,Sieved.gather_pay,sum_mul,sum_mul]
  exact sum_le_sum h

end Erdos1189.Sieved.Meter.Outer
