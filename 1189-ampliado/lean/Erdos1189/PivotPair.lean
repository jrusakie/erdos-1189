import Erdos1189.PivotCut
namespace Erdos1189.Pivot
open Finset
noncomputable section
open scoped Classical
variable {K V α ι : Type} [Field K] [AddCommGroup V] [Module K V]
    {f : α → V} {R : V →ₗ[K] V} {g : V →ₗ[K] K}
    {G : List (V →ₗ[K] K)} {l : List α} {x y : α}

/-! Encode and decode a list of rank-one terms using a common
width r. Truncation does not occur when the list has length ≤ r. -/

variable {r n : ℕ}

def writeOne (h : V →ₗ[K] K) (B : V →ₗ[K] (Fin n → K)) :
    V →ₗ[K] (Fin (n+1) → K) where
  toFun v i := Fin.cases (h v) (B v) i
  map_add' x y := by
    ext i
    cases i using Fin.cases <;> simp
  map_smul' t x := by
    ext i
    cases i using Fin.cases <;> simp

def tail (K : Type) [Field K] (n : ℕ) :
    (Fin (n+1) → K) →ₗ[K] (Fin n → K) where
  toFun v i := v i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def encode : (r : ℕ) → List (Part K V α) → V →ₗ[K] (Fin r → K)
  | 0,_ => 0
  | _+1,[] => 0
  | r+1,(_,_,h)::l => writeOne h (encode r l)

def decode : (r : ℕ) → List (Part K V α) → (Fin r → K) →ₗ[K] V
  | 0,_ => 0
  | _+1,[] => 0
  | r+1,(_,q,_)::l => (LinearMap.proj (0 : Fin (r+1)) : (Fin (r+1) → K) →ₗ[K] K).smulRight q + (decode r l).comp (tail K r)

theorem code (l : List (Part K V α)) (t : l.length ≤ r) (v : V) :
    decode r l (encode r l v) = rebuild l v := by
  induction r generalizing l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero t)
    subst l
    simp [rebuild,decode]
  | succ r ih =>
    match l with
    | [] => simp [rebuild,decode]
    | (x,q,h)::l =>
      rw [encode,decode,LinearMap.add_apply,LinearMap.comp_apply,rebuild,LinearMap.add_apply]
      have e : tail K r (writeOne h (encode r l) v) = encode r l v := by ext; simp [tail,writeOne]
      rw [e,ih l (Nat.le_of_succ_le_succ t)]
      rfl

end
end Erdos1189.Pivot
