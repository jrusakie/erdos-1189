import Erdos1189.HankelDevice
namespace Erdos1189.Pivot
open Finset
noncomputable section
open scoped Classical
variable {K V α ι : Type} [Field K] [AddCommGroup V] [Module K V]
    {f : α → V} {R : V →ₗ[K] V} {g : V →ₗ[K] K}
    {G : List (V →ₗ[K] K)} {l : List α} {x y : α}

/-! Incremental rank-one interpolation. The input columns are
presented in priority order. A retained column has a label, a residual
vector and a linear coordinate. Both lists are finite inputs. -/

abbrev Part (K V α : Type) [Field K] [AddCommGroup V] [Module K V] :=
  α × V × (V →ₗ[K] K)

def findRow (G : List (V →ₗ[K] K)) (v : V) :=
  G.find? (fun g => decide (g v ≠ 0))

theorem absent {v : V} (e : findRow G v = none) (m : g ∈ G) : g v = 0 := by
  simpa using List.find?_eq_none.mp e g m

theorem present {v : V} (e : findRow G v = some g) : g ∈ G ∧ g v ≠ 0 :=
  ⟨List.mem_of_find?_eq_some e,by simpa using List.find?_some e⟩

def row (R : V →ₗ[K] V) (q : V) (g : V →ₗ[K] K) :=
  (g q)⁻¹ • (g.comp R)

def outer (q : V) (h : V →ₗ[K] K) : V →ₗ[K] V :=
  h.smulRight q

def next (R : V →ₗ[K] V) (q : V) (g : V →ₗ[K] K) := R - outer q (row R q g)

theorem move (R : V →ₗ[K] V) (q : V) (g : V →ₗ[K] K) (z : V) :
    next R q g z = R z - ((g q)⁻¹ * g (R z)) • q := rfl

theorem removed (R : V →ₗ[K] V) {q : V} (a : g q ≠ 0) (z : V) :
    g (next R q g z) = 0 := by
  rw [move,map_sub,map_smul,smul_eq_mul,mul_comm _ (g q),←mul_assoc,
      mul_inv_cancel₀ a,one_mul,sub_self]

theorem removed_self (R : V →ₗ[K] V) {z : V} (a : g (R z) ≠ 0) :
    next R (R z) g z = 0 := by
  rw [move,inv_mul_cancel₀ a,one_smul,sub_self]

def steps (f : α → V) (G : List (V →ₗ[K] K)) :
    List α → (V →ₗ[K] V) → List (Part K V α)
  | [],_ => []
  | x::l,R =>
    let q := R (f x)
    match findRow G q with
    | none => steps f G l R
    | some g => (x,q,row R q g) :: steps f G l (next R q g)

def solve (f : α → V) (G : List (V →ₗ[K] K)) (l : List α) :=
  steps f G l LinearMap.id

def rebuild : List (Part K V α) → (V →ₗ[K] V)
  | [] => 0
  | (_,q,h)::B => outer q h + rebuild B

end
end Erdos1189.Pivot
