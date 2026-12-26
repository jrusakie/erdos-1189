import Erdos1189.RestrictedPrice
import Erdos1189.PriceTriangle
/-! Three choices can force a support inside every covering subfamily. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Grid Small Erdos1189.Row
variable {A B C X Y : Finset ℕ} {z : ℕ → ℕ}

theorem unique_price (h : groups L k U a = {A}) (v : score L k U p a = 1) :
    p (trace a A) = 1 := by rwa [score,h,sum_singleton] at v

theorem forced_value (h : groups L k U a = {A}) (j : groups L k U g = {B})
    (n : groups L k U z = {A,B,C}) (e : A ≠ B) (t : A ≠ C) (y : B ≠ C)
    (s : same A a z) (v : same B g z)
    (f : score L k U p a = 1) (w : score L k U p g = 1) (r : score L k U p z = 1) :
    p (trace z C) = -1 := by
  have b := unique_price h f
  have c := unique_price j w
  rw [score,n,sum_insert (by simp [e,t]),sum_insert (by simp [y]),sum_singleton,
    ←same_pattern s,←same_pattern v,b,c] at r
  linarith

theorem forced_face (d : ∀ i ∈ U, 1 < i) (j : period U = L) (c : U.card ≤ k)
    (h : groups L k U a = {A}) (t : groups L k U g = {B})
    (n : groups L k U z = {A,B,C}) (e : A ≠ B) (m : A ≠ C) (y : B ≠ C)
    (s : same A a z) (v : same B g z)
    (f : ∀ i ∈ U, 0 < a i ∧ a i ≤ r+1) (w : ∀ i ∈ U, 0 < g i ∧ g i ≤ r+1)
    (o : ∀ i ∈ U, 0 < z i ∧ z i ≤ r+1) (l : X ⊆ U) (x : IsCoveringSet X) :
    C ⊆ X := by
  have q : Down (fun T => T ⊆ X) := fun _ _ h g => h.trans g
  have b := screen_complete d q ⟨X,l,(card_le_card l).trans c,Subset.rfl,x⟩ r
  have u := (price_rule _ (sort_nodup U (· ≤ ·))).mp b
  rw [sort_toFinset,j] at u
  obtain ⟨_,p,billable⟩ := u
  have pp := forced_value h t n e m y s v (billable a f) (billable g w) (billable z o)
  have ss := (mem_groups.mp (show C ∈ groups L k U z by rw [n]; simp)).2.1
  rw [prune,trace_support (T:=C) (fun i h => (o i (ss h)).1)] at pp
  by_contra ht
  rw [ite_eq_right ht] at pp
  norm_num at pp

end
end Erdos1189.Pattern
