import Erdos1189.PlacementCRT
import Erdos1189.PlacementJoint
/-! Readouts are faithful. Solving the pairwise congruences gives actual covering marks. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


variable {ρ : Index → Index → K} {q q' : Placement L k U}

def Matches (L : ℕ) (ξ : K) (U : Mask) (ρ : Index → Index → K) (f : Choice) :=
  ∀ i ∈ U, ∀ j ∈ U, ∀ d, d ∣ i → d ∣ j → ∀ P Q, Ladder L U i P → Ladder L U j Q →
    recover ρ P Q i j d = (ξ^(L/d)) ^ f j / (ξ^(L/d)) ^ f i

theorem read_marks (a : U.card = k) (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ U, i ∣ L) (e : Known L ξ q ρ) : Matches L ξ U ρ q.val.2 :=
  fun _ w _ z _ t l _ _ u y => read_difference a p h v u y w z e t l

theorem compare_marks (a : U.card = k) (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ U, i ∣ L) (m : First (Phase.marks L ξ) k U)
    (e : Known L ξ q ρ) (r : Matches L ξ U ρ f) : Deltas U q.val.2 f := by
  intro i w j z d l n
  obtain ⟨P,u⟩ := internal p h v m a q w
  obtain ⟨Q,t⟩ := internal p h v m a q z
  have b := (read_difference a p h v u t w z e l n).symm.trans (r _ w _ z _ l n P Q u t)
  have dn := Nat.pos_of_dvd_of_pos (l.trans (v _ w)) p
  have y := h.pow p (Nat.div_mul_cancel (l.trans (v _ w))).symm
  have u := y.ne_zero dn.ne'
  rw [div_eq_div_iff (pow_ne_zero _ u) (pow_ne_zero _ u),←pow_add,←pow_add] at b
  exact power_same dn y b

theorem determined (a : U.card = k) (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ U, i ∣ L) (m : First (Phase.marks L ξ) k U)
    (e : Known L ξ q ρ) (r : Known L ξ q' ρ) :
    Quot.mk Related q = Quot.mk Related q' := by
  have z := compare_marks a p h v m e (read_marks a p h v r)
  have y := q.property.regular
  have w := q'.property.regular
  have t := q'.property.off
  rw [all_active a] at y w t
  obtain ⟨n,l,g⟩ := translate p v y w t z
  exact Quot.sound ⟨n,l,(all_active a q').trans (all_active a q).symm,by rwa [all_active a]⟩

theorem decode (a : u.toFinset.card = k) (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ u.toFinset, i ∣ L) (m : First (Phase.marks L ξ) k u.toFinset)
    (d : u.Nodup) (e : joint L k u ρ) (r : Matches L ξ u.toFinset ρ f)
    (w : Regular u.toFinset f) (z : ∀ i ∉ u.toFinset, f i = 0) :
    Placed L k u.toFinset u.toFinset f := by
  obtain ⟨q,b⟩ := (joint_iff v p h m d a ρ).mp e
  have y := q.property
  rw [all_active a] at y
  obtain ⟨n,l,g⟩ := translate p v y.regular w z (compare_marks a p h v m b r)
  rw [g]
  exact rotate_solves v p y l

end
end Erdos1189.Fibre
