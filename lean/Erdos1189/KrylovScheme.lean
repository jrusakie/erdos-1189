import Erdos1189.RegisterProject
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace Erdos1189.Krylov
open Finset
variable {V : Type 1} {I : Type} {x y z a b r v : V} {l : List V} {m n : ℕ}

/-! Orthogonal splitting on any representation. None of the
operations is supplied with an index set of coordinates. -/

structure Scheme (V : Type 1) where
  start : V
  mix : V → ℚ → V → V
  act : V → V
  dot : V → V → ℚ

namespace Scheme
variable (F : Scheme V)

/-- Remove a previously computed image direction, before applying the map. -/
def dropAlong (x z : V) :=
  F.mix x (-(F.dot (F.act x) (F.act z) / F.dot (F.act z) (F.act z))) z

def reduce : List V → V → V
  | [],x => x
  | z::l,x => F.dropAlong (reduce l x) z

def ratio (r z : V) := F.dot r (F.act z) / F.dot (F.act z) (F.act z)

def go : ℕ → List V → V → V → V × V
  | 0,_,r,v => (r,v)
  | n+1,l,r,v =>
    if F.dot (F.act r) (F.act r) = 0 then (r,v)
    else
      let z := F.reduce l (F.act r)
      let t := F.ratio r z
      go n (z::l) (F.mix r (-t) (F.act z)) (F.mix v t z)

def project (n : ℕ) (b : V) := F.go (n+1) [] b F.start

def orthogonal (l : List V) (x : V) := ∀ y ∈ l, F.dot x (F.act y) = 0

def safe (l : List V) :=
  l.Pairwise (fun i j => F.dot (F.act i) (F.act j) = 0) ∧
  ∀ y ∈ l, F.dot (F.act y) (F.act y) ≠ 0

end Scheme

variable [Fintype I]

structure Model (F : Scheme V) (E : V → I → ℚ) : Prop where
  start (i : I) : E (F.act F.start) i = 0
  step (x : V) (t : ℚ) (y : V) (i : I) : E (F.mix x t y) i = E x i + t * E y i
  image (x : V) (t : ℚ) (y : V) (i : I) :
    E (F.act (F.mix x t y)) i = E (F.act x) i + t * E (F.act y) i
  reads (x y : V) : F.dot x y = ∑ i, E x i * E y i
  symmetric (x y : V) : F.dot x (F.act y) = F.dot (F.act x) y

end Erdos1189.Krylov
