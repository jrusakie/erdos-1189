import Erdos1189.PackedAnswer
namespace Erdos1189.Packed
open Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}
variable {F : Device → Device} {P : Readout → Readout} {M N : Readout}

/-! The maximizing support may change with the chosen basis.
The maximum value cannot change. -/

open Transport
variable {C : Passes}

def price (A : Passes) (k x : ℕ) := bestMass (records k x (tableAt A k x))
def totalPrice (A : Passes) (k : ℕ) := price A k (3 * 2^(k-3))

theorem beam (c : certified C) (k x : ℕ) :
    (records k x (tableAt C k x)).card ≤
    Hankel.limit binarySet (sites k x) k 2 * ((sites k x).length+1) :=
  (record_limit ..).trans (Nat.mul_le_mul_right _ (final_width (c k x).2 _))

theorem better (A B : Collection)
    (h : ∀ S ∈ A, ∃ T ∈ B, rationalMass S ≤ rationalMass T) :
    bestMass A ≤ bestMass B := by
  by_cases a : A.Nonempty
  · obtain ⟨S,m,e⟩ := mem_image.mp (max'_mem (A.image rationalMass) (image_nonempty.mpr a))
    obtain ⟨T,t,g⟩ := h S m
    have b : B.Nonempty := ⟨T,t⟩
    rw [bestMass,bestMass,dite_eq_left a,dite_eq_left b,←e]
    exact g.trans (le_max' _ _ (mem_image_of_mem _ t))
  rw [bestMass,dite_eq_right a,bestMass]
  split
  next b =>
    obtain ⟨T,_,e⟩ := mem_image.mp (max'_mem (B.image rationalMass) (image_nonempty.mpr b))
    rw [←e,rationalMass]
    exact sum_nonneg fun _ _ => by positivity
  exact le_rfl

theorem transfer
    (e : ∀ S ⊆ (sites k x).toFinset,
      Register.score (focus (sites k x) k M) (sites k x) (bits S) =
      Register.score (focus (sites k x) k N) (sites k x) (bits S)) :
    bestMass (records k x M) ≤ bestMass (records k x N) := by
  refine better _ _ ?_
  intro S m
  obtain ⟨s,t⟩ := Selective.eligible m
  rw [e S s] at t
  exact Selective.enough (site_ok k x).1 s (fun j => (j : ℚ)⁻¹) t

theorem price_exact (c : certified C) (k x : ℕ) : price C k x = priceAt k x := by
  obtain ⟨d,v,_⟩ := site_ok k x
  obtain ⟨f,g⟩ := c k x
  let u := sites k x
  have e (S : Mask) (m : S ⊆ u.toFinset) :
      Register.score (focus u k (tableAt C k x)) u (bits S) =
      Register.score (focus u k (program u)) u (bits S) := by
    rw [focus,focus,times_score,times_score,grade_score d m]
    by_cases q : S.card = k
    · rw [tableAt,agrees d v f g m q.le]
    simp [q]
  exact le_antisymm (transfer e) (transfer (fun S m => (e S m).symm))

theorem maximum_exact (c : certified C) (k : ℕ) : (totalPrice C k : ℝ) = maxReciprocalSum k := by
  rw [totalPrice,price_exact c]
  exact Orbit.maximum_exact k

end
end Erdos1189.Packed
