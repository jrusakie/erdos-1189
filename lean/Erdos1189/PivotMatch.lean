import Erdos1189.PivotWire
namespace Erdos1189.Pivot
open Finset Matrix Erdos1189.Register Erdos1189.Hankel
noncomputable section
open scoped Classical
variable {K α ι : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Accuracy through every cut. It is enough for the decoded
suffix to agree on all prefix observations. It need not agree
as a vector of raw states. -/

theorem next_column {x : M.state → K} (t : ↥(d i)) (b : Letters d u)
    (e : Hankel.trace M d (i::p) x = column M d (i::p) u b) :
    Hankel.trace M d p (M.turn i t *ᵥ x) = Hankel.trace M d p (right M d (i::u) (join t b)) := by
  ext a
  change left M d p a ⬝ᵥ (M.turn i t *ᵥ x) = column M d p (i::u) (join t b) a
  rw [dotProduct_mulVec,shift]
  exact congrFun e (join t a)

theorem aligned (n : u.Nodup) (t : peak M d p u ≤ r) (b : Letters d u) :
    Hankel.trace M d p (decode r (pieces M d p u) (right (out M d r p u) d u b)) =
      column M d p u b := by
  induction u generalizing p with
  | nil =>
    have e : (right (out M d r p []) d [] b : Fin r → K) =
        encode r (pieces M d p []) (right M d [] b) := by
      simp only [out,wire]
      rfl
    rw [e,code _ t,recover_all]
  | cons i u ih =>
    obtain ⟨l,n⟩ := List.nodup_cons.mp n
    obtain ⟨v,q⟩ := max_le_iff.mp t
    let a : ↥(d i) × Letters d u := b
    change Hankel.trace M d p (decode r (pieces M d p (i::u))
      (right (out M d r p (i::u)) d (i::u) (join a.1 a.2))) = _
    rw [connected M d p r l,code _ v,unchanged (next_column a.1 a.2 (ih n q a.2))]
    exact recover_all M d p (i::u) b

def compact (d : ℕ → Finset α) (u : List ℕ) (M : Machine K α) :=
  let r := peak M d [] u
  let z := wire M d r [] u
  flat z.1 (M.first ᵥ* LinearMap.toMatrix' (decode r (pieces M d [] u))) z.2

theorem correct (n : u.Nodup) (M : Machine K α) (d : ℕ → Finset α) :
    together M (compact d u M) d u := by
  let r := peak M d [] u
  let z := wire M d r [] u
  let D := decode r (pieces M d [] u)
  let f := M.first ᵥ* LinearMap.toMatrix' D
  intro b
  let x : Fin r → K := right (out M d r [] u) d u b
  have a : (right (compact d u M) d u b : Fin r → K) = x :=
    untouched (U:=z.1) (T:=z.1) (f:=0) (h:=f) (g:=z.2) (fun _ _ => rfl) b
  have j := congrFun (aligned (M:=M) (p:=[]) n le_rfl b) (nil d)
  change M.first ⬝ᵥ D x = column M d [] u b (nil d) at j
  change _ = f ⬝ᵥ right (compact d u M) d u b
  rw [a,←j,←LinearMap.toMatrix'_mulVec D x,dotProduct_mulVec]

theorem width_exact (M : Machine K α) (d : ℕ → Finset α) (u : List ℕ) :
    width (compact d u M) = peak M d [] u := Fintype.card_fin _

theorem minimal (h : together M N d u) :
    width (compact d u M) ≤ width N := by
  rw [width_exact]
  exact peak_le (required h le_rfl)

end
end Erdos1189.Pivot
