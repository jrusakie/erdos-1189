import Erdos1189.PivotPair
namespace Erdos1189.Pivot
open Finset Matrix Erdos1189.Register Erdos1189.Hankel
noncomputable section
open scoped Classical
variable {K α ι : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! The width is read directly from the lists. Every compressed
transition goes from one packet of coordinates to the previous one
by a single letter of the original machine. -/

def peak (M : Machine K α) (d : ℕ → Finset α) : List ℕ → List ℕ → ℕ
  | p,[] => (pieces M d p []).length
  | p,i::w => max (pieces M d p (i::w)).length (peak M d (i::p) w)

theorem peak_le (h : fits M d r (p.reverse ++ u)) : peak M d p u ≤ r := by
  induction u generalizing p with
  | nil => exact (parts_le ..).trans (h p [] rfl)
  | cons i u ih =>
    rw [peak]
    refine max_le ((parts_le ..).trans (h _ _ rfl)) (ih ?_)
    simpa using h

def arm (M : Machine K α) (d : ℕ → Finset α) (p u : List ℕ) (i r : ℕ)
    (T : Steps α K r) : Steps α K r :=
  fun j t => if j = i then
    LinearMap.toMatrix' ((encode r (pieces M d p (i::u))).comp
      ((M.turn i t).mulVecLin.comp (decode r (pieces M d (i::p) u))))
  else T j t

def wire (M : Machine K α) (d : ℕ → Finset α) (r : ℕ) :
    List ℕ → List ℕ → Steps α K r × (Fin r → K)
  | p,[] => (fun _ _ => 0,encode r (pieces M d p []) M.last)
  | p,i::w =>
    let z := wire M d r (i::p) w
    (arm M d p w i r z.1,z.2)

def out (M : Machine K α) (d : ℕ → Finset α) (r : ℕ) (p u : List ℕ) :=
  let z := wire M d r p u
  flat z.1 0 z.2

theorem connected (M : Machine K α) (d : ℕ → Finset α) (p : List ℕ)
    (r : ℕ) (n : i ∉ u) (t : ↥(d i)) (b : Letters d u) :
    (right (out M d r p (i::u)) d (i::u) (join t b) : Fin r → K) =
      encode r (pieces M d p (i::u))
        (M.turn i t *ᵥ decode r (pieces M d (i::p) u) (right (out M d r (i::p) u) d u b)) := by
  let z := wire M d r (i::p) u
  let T := arm M d p u i r z.1
  have e : ∀ j ∈ u, T j = z.1 j := by
    intro j h
    have q : j ≠ i := fun f => n (f ▸ h)
    funext a
    simp [T,arm,q]
  simp only [out,wire]
  change T i t *ᵥ right (flat T 0 z.2) d u b = _
  rw [untouched (h:=0) (f:=0) e b]
  have y : T i t = LinearMap.toMatrix' ((encode r (pieces M d p (i::u))).comp
      ((M.turn i t).mulVecLin.comp (decode r (pieces M d (i::p) u)))) := by simp [T,arm]
  rw [y]
  exact LinearMap.toMatrix'_mulVec ((encode r (pieces M d p (i::u))).comp
    ((M.turn i t).mulVecLin.comp (decode r (pieces M d (i::p) u))))
    (right (flat z.1 0 z.2) d u b)

end
end Erdos1189.Pivot
