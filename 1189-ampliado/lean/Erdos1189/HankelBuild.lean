import Erdos1189.HankelStrip
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Achieve all cut bounds at once, padding to any common width.
The only matrices in the recursion are linear encoders, decoders
and letter restrictions. -/

def fits (M : Machine K α) (d : ℕ → Finset α) (r : ℕ) (u : List ℕ) :=
  ∀ p v : List ℕ, p.reverse ++ v = u → rankAt M d p v ≤ r

theorem strip (n : u.Nodup) (h : fits M d r (p.reverse ++ u)) :
    ∃ (T : Steps α K r) (g : Fin r → K) (D : (Fin r → K) →ₗ[K] (Letters d p → K)),
      ∀ b : Letters d u, D (right (flat T 0 g) d u b) = column M d p u b := by
  induction u generalizing p with
  | nil =>
    obtain ⟨E,D,q⟩ := pad (layer M d p []) (h p [] rfl)
    refine ⟨fun _ _ => 0,E (column M d p [] (nil d)),D,fun b => ?_⟩
    exact q _ (lifted M d p [] (nil d))
  | cons i u ih =>
    obtain ⟨f,l⟩ := List.nodup_cons.mp n
    have e : (i::p).reverse ++ u = p.reverse ++ (i::u) := by simp
    obtain ⟨T,g,A,t⟩ := ih (p:=i::p) l (e.symm ▸ h)
    obtain ⟨E,D,q⟩ := pad (layer M d p (i::u)) (h p (i::u) rfl)
    refine ⟨splice T d i p E A,g,D,fun c => ?_⟩
    let b : ↥(d i) × Letters d u := c
    have y : observe K b.1 p (column M d (i::p) u b.2) = column M d p (i::u) c := by
      funext a
      exact (shift M b.1 a b.2).symm
    have z := inserted T g f E A b.1 b.2
    rw [t,y] at z
    exact (congrArg D z).trans (q _ (lifted M d p (i::u) c))

def together (M N : Machine K α) (d : ℕ → Finset α) (u : List ℕ) :=
  ∀ b : Letters d u, column M d [] u b (nil d) = column N d [] u b (nil d)

theorem build (n : u.Nodup) (h : fits M d r u) :
    ∃ N : Machine K α, width N = r ∧ together M N d u := by
  obtain ⟨T,g,D,t⟩ := strip (p:=[]) n h
  let f := LinearMap.toMatrix' D (nil d)
  refine ⟨flat T f g,Fintype.card_fin _,fun b => ?_⟩
  have y := LinearMap.toMatrix'_mulVec D (right (flat T 0 g) d u b)
  have z : (right (flat T f g) d u b : Fin r → K) = right (flat T 0 g) d u b :=
    untouched (fun _ _ => rfl) b
  rw [← t b]
  exact ((congrFun y (nil d)).symm.trans (congrArg (fun v => f ⬝ᵥ v) z.symm))

end
end Erdos1189.Hankel
