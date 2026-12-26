import Erdos1189.SignalSpectrum
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register

/-! Only contractions of one fixed readout are needed to exhibit a
minimizer. Test larger moduli for dispensability first. -/

open Transport Transport.Direct
variable {Z : Bundle} {H : Readout}

def pick (u : List ℕ) (j : ℕ) (M : Readout) :=
  Scalar.trim (fun D => 0 < subtotal u M j D) (u.toFinset.sort (· ≥ ·)) u.toFinset

theorem recover (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (p : verified u k r Z H) (t : j ≤ k) (c : Profile.core k x ⊆ u.toFinset)
    (y : 0 < limit u (reveal u k Z H) j x) :
    let A := pick u j (reveal u k Z H)
    IsIrreducibleCoveringSet A ∧ A.card = j ∧ height A ≤ x ∧
      IsLeast (largestModulus j) (height A) := by
  let M := reveal u k Z H
  let R (A : Mask) := A ⊆ u.toFinset ∧ IsIrreducibleCoveringSet A ∧ A.card = j
  have g (D : Mask) : 0 < subtotal u M j D ↔ ∃ A ⊆ D, R A := by
    refine (positive_iff d v p t D).trans ?_
    exact exists_congr fun _ =>
      ⟨fun h => ⟨h.2.2.2,h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.2.1,h.2.2.1,h.2.2.2,h.1⟩⟩
  obtain ⟨T,e,q⟩ := (g _).mp y
  have f := (g _).mpr ⟨T,q.1,q⟩
  obtain ⟨_,⟨_,i,h⟩,z⟩ := Row.greedy g f _
    (fun _ m => (mem_sort _).mpr m) (pairwise_sort _ (· ≥ ·))
  have a : height (pick u j M) ≤ x :=
    (z.least ⟨q.1,q⟩).trans (height_le (fun _ b => Nat.le_of_lt_succ (mem_range.mp (e b))))
  refine ⟨i,h,a,⟨_,i,h,at_height i.1.nonempty⟩,?_⟩
  rintro n ⟨S,j',r',l⟩
  by_cases b : x ≤ n
  · exact a.trans b
  have w := (Profile.kept j' (r'.le.trans t) (fun _ m =>
    (l.2 m).trans (le_of_not_ge b))).trans c
  exact (z.least ⟨w,w,j',r'⟩).trans (height_le (fun _ m => l.2 m))

theorem output (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (c : Profile.core k x ⊆ u.toFinset) (p : evidence u k x r Z H) :
    let A := pick u k (reveal u k Z H)
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ height A = x ∧ IsLeast (largestModulus k) x := by
  obtain ⟨i,g,_,l⟩ := recover d v p.1 le_rfl c p.2.1
  have h := (minimum d v p.1 le_rfl le_rfl c).mp p.2
  exact ⟨i,g,l.unique h,h⟩

end
end Erdos1189.Indicator
