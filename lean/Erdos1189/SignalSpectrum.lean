import Erdos1189.SignalCounts
import Erdos1189.TrimBoth
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register

/-! One certificate at one ceiling settles every lower box and every
smaller degree, even when their pruned lists are different. -/

variable {Z : Bundle} {H : Readout}

def winsAt (u : List ℕ) (k x : ℕ) (M : Readout) :=
  0 < limit u M k x ∧ limit u M k (x-1) = 0

def evidence (u : List ℕ) (k x r : ℕ) (Z : Bundle) (H : Readout) :=
  verified u k r Z H ∧ winsAt u k x (reveal u k Z H)

def sites (k x : ℕ) := (Profile.core k x).sort (· ≤ ·)

theorem minimum (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (p : verified u k r Z H) (t : j ≤ k) (y : x ≤ n) (c : Profile.core k n ⊆ u.toFinset) :
    winsAt u j x (reveal u k Z H) ↔ IsLeast (largestModulus j) x := by
  rw [winsAt,counted d v p t y c,counted d v p t ((Nat.sub_le _ _).trans y) c,
    Nat.cast_pos,Nat.cast_eq_zero,RankGap.exact_at]

theorem spectrum (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (p : verified u k r Z H) (t : j ≤ k) (y : x+1 ≤ n) (c : Profile.core k n ⊆ u.toFinset) :
    limit u (reveal u k Z H) j x < limit u (reveal u k Z H) j (x+1) ↔
      x+1 ∈ largestModulus j := by
  rw [counted d v p t ((Nat.le_succ x).trans y) c,counted d v p t y c,
    Nat.cast_lt,RankGap.through]

theorem all_orders (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (p : verified u k r Z H) (t : j ≤ k) (y : 3 * 2^(j-3) ≤ n)
    (c : Profile.core k n ⊆ u.toFinset) :
    limit u (reveal u k Z H) j (3 * 2^(j-3)) = irreducibleCount j := by
  rw [counted d v p t y c,RankGap.all]

theorem site_ok (k x : ℕ) : (sites k x).Nodup ∧ (∀ i ∈ (sites k x).toFinset, 1 < i) ∧
    Profile.core k x ⊆ (sites k x).toFinset := by
  rw [sites,sort_toFinset]
  exact ⟨sort_nodup _ _,fun i z => proper _ _ i (Profile.contained _ _ z),Subset.rfl⟩

theorem certificate (h : k ≤ r) :
    IsLeast (largestModulus k) x ↔ ∃ Z H, evidence (sites k x) k x r Z H := by
  obtain ⟨d,v,c⟩ := site_ok k x
  constructor
  · intro l
    obtain ⟨Z,H,p⟩ := exists_verified d v h
    exact ⟨Z,H,p,(minimum d v p le_rfl le_rfl c).mpr l⟩
  rintro ⟨Z,H,p,q⟩
  exact (minimum d v p le_rfl le_rfl c).mp q

end
end Erdos1189.Indicator
