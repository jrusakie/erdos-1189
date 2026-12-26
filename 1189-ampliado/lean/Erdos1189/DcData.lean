import Erdos1189.DenseStock
import Erdos1189.DenseGrid
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-! The finite product plan for the dense construction. -/
namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

def prefixes (F : ℕ → Scope) (v : BandSet) : Finset Scope :=
  (v.biUnion F).powerset.filter fun S => ∀ i ∈ v, (S ∩ F i).card = 1

def enumerate (S : Scope) : ↥S ≃ Fin S.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe S)

def bead (S : Scope) (j : ℕ) : ℕ :=
  if h : 0 < S.card then
    ((enumerate S).symm ⟨j % S.card, Nat.mod_lt _ h⟩).val
  else 0

def cycleStock (S : Scope) : Stock :=
  (∑ p ∈ S, block {p} (p-2)) +
  ∑ j ∈ range S.card, block {bead S j, bead S (j+1)} 1

structure Data where
  D : ℕ
  V : Pattern
  F : ℕ → Scope
  l : ℕ
  f : ℕ → Scope
  d : BandSet → ℕ → ℕ
  Dp : ℕ → ℕ
  U : BandSet → Scope → Stock
  E : BandSet → Scope
  rank : BandSet → ℕ
  G : BandSet → ℕ
  A : BandSet → ℕ → ℕ
  cp : BandSet → ℕ → ℕ
  B : ℕ → ℕ → ℕ
  m : ℕ → ℕ
  C : BandSet → ℕ → ℕ

inductive Key where
  | gate (v : BandSet)
  | small (v : BandSet) (i : ℕ)
  | localLeaf (v : BandSet) (p : ℕ)
  | digit (i j : ℕ)
  | direct (v : BandSet) (c : ℕ)
  deriving DecidableEq

namespace Data
variable (t : Data)

def J : ℕ := 600 * t.D
def M : Scope := markers t.l t.f
def bands : Scope := t.V.biUnion id
def small (v : BandSet) : BandSet := v.filter (· ≤ 200 * t.D)
def large (v : BandSet) : BandSet := v.filter (200 * t.D < ·)
def leaves : Scope := t.bands.biUnion t.F
def primes : Scope := t.leaves ∪ t.V.biUnion t.E
def reduced (v : BandSet) : Scope :=
  t.E v ∪ (((t.large v).biUnion t.F).filter fun p => t.d v p < t.Dp p)
def reduction (v : BandSet) (p : ℕ) : ℕ :=
  if p ∈ t.E v then p-1 else t.Dp p - t.d v p
def direct (v : BandSet) : Scope := (t.reduced v).image (t.C v)
def digitQuota (p j : ℕ) : ℕ :=
  (p - t.Dp p) / t.J + if j < (p - t.Dp p) % t.J then 1 else 0

def key : Key → ℕ
  | .gate v => t.G v
  | .small v i => t.A v i
  | .localLeaf v p => t.cp v p
  | .digit i j => t.B i j
  | .direct _ c => c

def Used : Key → Prop
  | .gate v => v ∈ t.V
  | .small v i => v ∈ t.V ∧ i ∈ t.small v
  | .localLeaf v p => v ∈ t.V ∧ p ∈ (t.small v).biUnion t.F
  | .digit i j => i ∈ t.large t.bands ∧ j < t.J
  | .direct v c => v ∈ t.V ∧ c ∈ t.direct v

def circuits : Stock := ∑ i ∈ range t.l, cycleStock (t.f i)
def markerOnly : Stock := block t.M (2^t.l - t.V.card)
def gates : Stock :=
  ∑ v ∈ t.V, block (insert (t.G v) t.M) (t.G v - 1)

def smallStock (v : BandSet) (i : ℕ) : Stock :=
  block {t.G v, t.A v i} (t.A v i - (t.F i).card) +
    ∑ p ∈ t.F i, (block {t.A v i, t.cp v p} (t.cp v p - 1) +
                 block {t.cp v p, p} (p - t.d v p))

def largeStock (v : BandSet) (i : ℕ) : Stock :=
  ∑ j ∈ range t.J, block {t.G v, t.B i j} (t.B i j - t.m i)

def directStock (v : BandSet) : Stock :=
  (∑ c ∈ t.direct v, block {t.G v, c} (c-1)) +
  ∑ p ∈ t.reduced v, block {t.C v p, p} (t.reduction v p)

def controls (v : BandSet) : Stock :=
  (∑ i ∈ t.small v, t.smallStock v i) +
  (∑ i ∈ t.large v, t.largeStock v i) + t.directStock v

def sharedStock (i : ℕ) : Stock :=
  ∑ p ∈ t.F i, ∑ j ∈ range t.J, block {t.B i j, p} (t.digitQuota p j)

def terminals : Stock := ∑ v ∈ t.V, ∑ S ∈ prefixes t.F v, t.U v S

def plan : Stock :=
  t.circuits + t.markerOnly + t.gates +
  (∑ v ∈ t.V, t.controls v) + (∑ i ∈ t.large t.bands, t.sharedStock i) +
  t.terminals

def LoadBound : Prop :=
  ∀ H : Scope, H = ∅ ∨ (∃ v ∈ t.V, H ∈ prefixes t.F v) →
  ∀ p ∈ t.leaves, p ∉ H →
  (∑ v ∈ t.V, ∑ S ∈ (prefixes t.F v).filter (fun S => p ∈ S),
    ((∏ q ∈ S, t.d v q : ℕ) : ℝ) / (∏ q ∈ S \ H, ((q : ℝ) / (16 * (t.J : ℝ))))) ≤ 1

structure Sound : Prop where
  good : Good t.D t.V
  cycles : Markers t.l t.f
  ample : t.V.card ≤ 2^t.l
  marker_size : ∀ p ∈ t.M, 2 ≤ p
  prime_size : ∀ p ∈ t.primes, 2 ≤ p
  apart : Disjoint t.M t.primes
  aux_inj : Set.InjOn t.key {k | t.Used k}
  aux_free : ∀ k, t.Used k → t.key k ∉ t.M ∪ t.primes
  distinct : ∀ i ∈ t.bands, ∀ j ∈ t.bands, i ≠ j → Disjoint (t.F i) (t.F j)
  inhabited : ∀ i ∈ t.bands, (t.F i).Nonempty
  anti : ∀ v ∈ t.V, ∀ w ∈ t.V, ∀ S ∈ prefixes t.F v,
    ∀ T ∈ prefixes t.F w, T ⊆ S → w = v ∧ T = S
  extend : ∀ v ∈ t.V, ∀ i ∈ v, ∀ p ∈ t.F i, ∃ S ∈ prefixes t.F v, p ∈ S
  assemble : ∀ v ∈ t.V, ∀ u : ℕ → ℕ, (∀ i ∈ v, u i ∈ t.F i) →
    v.image u ∈ prefixes t.F v
  quota : ∀ v ∈ t.V, ∀ S ∈ prefixes t.F v, (t.U v S).card = ∏ p ∈ S, t.d v p
  reads : ∀ v ∈ t.V, ∀ S ∈ prefixes t.F v, ∀ T ∈ t.U v S,
    S ⊆ T ∧ T ⊆ S ∪ t.M ∪ t.E v ∧ Reads t.l t.f T
  extras_used : ∀ v ∈ t.V, ∀ p ∈ t.E v,
    ∃ S ∈ prefixes t.F v, ∃ T ∈ t.U v S, p ∈ T
  ordered : ∀ v ∈ t.V, ∀ w ∈ t.V, t.rank v ≤ t.rank w →
    Disjoint (t.E v) (w.biUnion t.F)
  extras_small : ∀ v ∈ t.V, Disjoint (t.E v) ((t.large t.bands).biUnion t.F)
  positive : ∀ v ∈ t.V, ∀ i ∈ v, ∀ p ∈ t.F i, 0 < t.d v p
  gate_space : ∀ v ∈ t.V,
    2 * ((∑ i ∈ t.small v, (t.A v i - (t.F i).card)) +
         (∑ i ∈ t.large v, ∑ j ∈ range t.J, (t.B i j - t.m i)) +
         (t.direct v).card) < t.G v
  small_size : ∀ v ∈ t.V, ∀ i ∈ t.small v,
    (t.F i).card < t.A v i ∧ ∀ p ∈ t.F i, 2*p < t.cp v p ∧ t.d v p < p
  large_size : ∀ i ∈ t.large t.bands,
    (t.F i).card = t.m i ^ t.J ∧ 0 < t.m i ∧
    (∀ j < t.J, t.m i < t.B i j) ∧ ∀ p ∈ t.F i,
      8 * t.J * t.Dp p < p ∧ 4 * t.J < p
  allowance : ∀ v ∈ t.V, ∀ i ∈ t.large v, ∀ p ∈ t.F i, t.d v p ≤ t.Dp p
  direct_size : ∀ v ∈ t.V, ∀ c ∈ t.direct v,
    2 * (∑ p ∈ (t.reduced v).filter (fun p => t.C v p = c), t.reduction v p) < c
  loads : t.LoadBound

end Data
end
end Erdos1189.Dense.Dc
