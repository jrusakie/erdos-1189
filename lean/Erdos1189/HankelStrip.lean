import Erdos1189.HankelPad
import Erdos1189.HankelRank
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Each compressed suffix is decoded into the whole corresponding
column. No reachability hypothesis is needed on arbitrary vectors. -/

abbrev Steps (α K : Type) (r : ℕ) := ℕ → α → Matrix (Fin r) (Fin r) K

def flat (T : Steps α K r) (f g : Fin r → K) : Machine K α where
  state := Fin r
  first := f
  last := g
  turn := T

def observe (K : Type) [Field K] (t : ↥(d i)) (p : List ℕ) :
    (Letters d (i::p) → K) →ₗ[K] (Letters d p → K) where
  toFun w a := w (join t a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem untouched {T U : Steps α K r} {f g h : Fin r → K}
    (m : ∀ j ∈ u, U j = T j) (b : Letters d u) :
    (right (flat U h g) d u b : Fin r → K) = right (flat T f g) d u b := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    let c : ↥(d i) × Letters d u := b
    change U i c.1 *ᵥ right (flat U h g) d u c.2 = T i c.1 *ᵥ right (flat T f g) d u c.2
    rw [m i List.mem_cons_self,ih (fun _ z => m _ (List.mem_cons_of_mem _ z))]

def splice (T : Steps α K r) (d : ℕ → Finset α) (i : ℕ) (p : List ℕ)
    (E : (Letters d p → K) →ₗ[K] (Fin r → K))
    (D : (Fin r → K) →ₗ[K] (Letters d (i::p) → K)) : Steps α K r :=
  fun j t => if j = i then
    if y : t ∈ d i then LinearMap.toMatrix' (E.comp ((observe K ⟨t,y⟩ p).comp D))
    else 0
  else T j t

theorem inserted (T : Steps α K r) (g : Fin r → K) (f : i ∉ u)
    (E : (Letters d p → K) →ₗ[K] (Fin r → K))
    (D : (Fin r → K) →ₗ[K] (Letters d (i::p) → K)) (t : ↥(d i)) (b : Letters d u) :
    (right (flat (splice T d i p E D) 0 g) d (i::u) (join t b) : Fin r → K) =
      E (observe K t p (D (right (flat T 0 g) d u b))) := by
  let U := splice T d i p E D
  have y (j : ℕ) (m : j ∈ u) : U j = T j := by
    have e : j ≠ i := fun z => f (z ▸ m)
    funext a
    simp [U,splice,e]
  change U i t *ᵥ right (flat U 0 g) d u b = _
  rw [untouched (h:=0) (f:=0) y b]
  have z : U i t = LinearMap.toMatrix' (E.comp ((observe K t p).comp D)) := by
    simp [U,splice,t.2]
  rw [z]
  exact LinearMap.toMatrix'_mulVec (E.comp ((observe K t p).comp D)) (right (flat T 0 g) d u b)

end
end Erdos1189.Hankel
