import Erdos1189.HbProtect
import Erdos1189.FdBill

/-! Every attainable label has an irreducible witness in the stock.
The sublinear bound for the period cost holds uniformly over all
sublists, so each stable sublist has room for unrestricted deletions. -/
namespace Erdos1189.Sieved
open Finset Filter Grid Shell
open scoped Classical

theorem stable_stock (x : ℕ) : Stable (Shell.Hull.stockAt x) := by
  apply Subset.antisymm _ (Profile.fewer _)
  intro d hd
  obtain ⟨S,h,m,v⟩ := (Hull.stock_iff x d).mp hd
  have t : d ∈ Profile.peel S := (le_of_eq (Profile.inside_irreducible h)) m
  exact Profile.monotone (Hull.covers h v) t

private theorem stock_capped (x : ℕ) : Hull.stockAt x ⊆ capped x := by
  intro d hd
  obtain ⟨S,h,m,v⟩ := (Hull.stock_iff x d).mp hd
  exact cap_mem h v m

theorem room_final : ∀ᶠ k : ℕ in atTop, Room (Fixed.finalStock k) k := by
  obtain ⟨C,c⟩ := pointwise_linear
  filter_upwards [whole_cost (C+1) 4 (by omega),eventually_ge_atTop 5] with k pay l
  let x := (erdos_1189.parts.ii.answer k).1
  have bound : x ≤ (C+1)*k := (c k l).2.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))
  intro D sub h
  have small := pay x bound D (sub.trans (stock_capped x))
  obtain ⟨A,ha,a,g⟩ := h.protect (fun d hd => Hull.valid x d (sub hd))
  exact ⟨A,ha,by omega,g⟩

end Erdos1189.Sieved
