import Erdos1189.DcCritical

/-! A finite selector with one or more marker readings per terminal. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

structure Selector where
  L : ℕ
  Z : ℕ
  H : ℕ
  Hq : ℕ → ℕ
  U : ℕ → ℕ
  q0 : ℕ

inductive Slot where
  | switch
  | reg
  | main
  | test (q : ℕ)
  | index (i : ℕ)
  deriving DecidableEq

def Used (t : Dc.Data) : Slot → Prop
  | .switch | .reg | .main => True
  | .test q => q ∈ t.M
  | .index i => i < t.V.card

namespace Selector
variable (a : Selector) (t : Dc.Data)

def key : Slot → ℕ
  | .switch => a.L
  | .reg => a.Z
  | .main => a.H
  | .test q => a.Hq q
  | .index i => a.U i

def switches : Stock :=
  block {a.L} (a.L - (t.M.card + 1)) +
  block {a.L,a.H} (a.H-1) +
  ∑ q ∈ t.M, block {a.L,a.Hq q} (a.Hq q - 1)

def registers : Stock :=
  ∑ i ∈ range t.V.card,
    (block {a.Z,a.U i} (t.V.card - 1) +
     ∑ q ∈ t.M, block {a.U i,q} (a.U i - 1))

def trial (q : ℕ) : Stock :=
  block {a.Hq q,a.Z} (a.Z-t.V.card) +
  block {a.Hq q,q} (q-t.V.card) +
  block {a.Hq q,a.Z,q} t.V.card

def main : Stock :=
  block {a.H,a.Z} (a.Z-t.V.card) +
  ∑ q ∈ t.M, block {a.H,q} (q-t.V.card)

def gates : Stock :=
  ∑ v ∈ t.V, block {a.H,a.q0,t.G v} (t.G v - 1)

def stock : Stock :=
  a.switches t + a.registers t + (∑ q ∈ t.M, a.trial t q) +
    a.main t + a.gates t

def plan : Stock :=
  a.stock t + (∑ v ∈ t.V, t.controls v) +
    (∑ i ∈ t.large t.bands, t.sharedStock i) + t.terminals

end Selector

structure Sound (t : Dc.Data) (a : Selector) : Prop where
  good : Good t.D t.V
  many : 3 ≤ t.V.card
  markers : 2 ≤ t.M.card
  base : a.q0 ∈ t.M
  seen : ∀ q ∈ t.M, ∃ v ∈ t.V, ∃ S ∈ prefixes t.F v, ∃ T ∈ t.U v S, q ∈ T
  key_inj : Set.InjOn a.key {k | Used t k}
  key_free : ∀ k, Used t k → a.key k ∉ t.M ∪ t.primes
  key_apart : ∀ k, Used t k → ∀ j, t.Used j → a.key k ≠ t.key j
  switch_size : t.M.card + 1 < a.L
  reg_size : t.V.card < a.Z
  index_size : ∀ i < t.V.card, 2 * t.V.card < a.U i
  marker_room : ∀ q ∈ t.M, t.V.card + (∑ i ∈ range t.V.card, a.U i) < q
  main_room : 2 * ((a.Z - t.V.card) + (∑ q ∈ t.M, (q - t.V.card)) +
    (∑ v ∈ t.V, (t.G v - 1))) < a.H
  test_room : ∀ q ∈ t.M, 2 * ((a.Z - t.V.card) + (q - t.V.card) + t.V.card) < a.Hq q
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
    S ⊆ T ∧ T ⊆ S ∪ t.M ∪ t.E v ∧ (T ∩ t.M).Nonempty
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

end
end Erdos1189.Dense.Kc
