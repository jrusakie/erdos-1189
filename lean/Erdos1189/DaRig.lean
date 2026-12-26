import Erdos1189.DaPortable
import Erdos1189.DlSeats

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

structure Rig where
  z : Layout
  m : ℕ → ℕ
  B : ℕ → ℕ → ℕ
  G : Scope → ℕ
  A : Scope → ℕ → ℕ → ℕ

def reserved (D : ℕ) (B : ℕ → ℕ → ℕ) : Scope :=
  (range (600*D)).biUnion fun i => (range (600*D)).image (B i)

theorem reserved_card (D : ℕ) (B : ℕ → ℕ → ℕ) : (reserved D B).card ≤ (600*D)^2 := by
  refine card_biUnion_le.trans ?_
  have h (i : ℕ) (_ : i ∈ range (600*D)) :
      ((range (600*D)).image (B i)).card ≤ 600*D := card_image_le.trans (card_range _).le
  simpa [sq] using sum_le_sum h

namespace Rig

variable (r : Rig)

def param (v : Scope) (p : ℕ) : ℕ × ℕ :=
  if p ∈ r.z.extras v then (2,p) else (3,p/r.z.n^(100*r.z.D))
def settings (v : Scope) (p : ℕ) := r.A v (r.param v p).1 (r.param v p).2

def data (d : Choice) : Dc.Data where
  D := r.z.D
  V := r.z.V
  F := r.z.F
  l := r.z.l
  f := r.z.f
  d := d
  Dp := allow r.z.n r.z.D
  U := r.z.finalRows d
  E := r.z.extras
  rank := rank
  G := r.G
  A := fun v => r.A v 0
  cp := fun v => r.A v 1
  B := r.B
  m := r.m
  C := r.settings

def bands := r.z.V.biUnion id
def small (v : Scope) := v.filter (· ≤ 200*r.z.D)
def large (v : Scope) := v.filter (200*r.z.D < ·)
def allLarge (v : Scope) := (r.large v).biUnion r.z.F
def altered (v : Scope) := r.z.extras v ∪ r.allLarge v
def switches (v : Scope) := (r.altered v).image (r.settings v)
def n := r.z.n
def D := r.z.D

structure Ready : Prop where
  valid : r.z.Legal
  grid : ∀ i ∈ r.bands, (r.z.F i).card = r.m i ^ (600*r.z.D) ∧ 0 < r.m i ∧ r.m i ≤ r.z.n
  low : BSupply r.z.n r.z.D r.B
  high : GASupply r.z.n r.z.D r.z.V r.G r.A
  indices : r.z.L = reserved r.z.D r.B
  largeN : 600*r.z.D + r.z.V.card + 100 ≤ r.z.n
  cyc : 2^r.z.l ≤ r.z.n ∧ volume r.z.M ≤ r.z.n
  avg : ∀ i ∈ r.bands, (∑ p ∈ r.z.F i, (p:ℝ)⁻¹) ≤ 2
  rows : r.z.V.card * (50*(600*r.z.D))^(600*r.z.D) ≤ r.z.n

structure Active (d : Choice) : Prop where
  good : r.Ready
  fit : r.z.Applied d

variable {r : Rig} {d : Choice} {v S : Scope} {i p : ℕ}

theorem Ready.field (h : r.Ready) : Layer r.z.n r.z.D r.z.V r.z.F := h.valid.fields

theorem Ready.ge (h : r.Ready) : 100 ≤ r.z.D := h.field.good.large

theorem Ready.cap (h : r.Ready) : r.Active r.z.star := ⟨h,h.valid.full⟩

theorem Ready.small_index (h : r.Ready) (hi : i ∈ r.bands) : i < 600*r.z.D :=
  by have := h.field.good.range hi; omega

theorem Active.at_large (h : r.Active d) (hv : v ∈ r.z.V) (hp : p ∈ r.allLarge v) :
    d v p < allow r.z.n r.z.D p := by
  obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hp
  obtain ⟨e,lg⟩ := mem_filter.mp hj
  exact ((h.fit.offer.amounts _ hv _ e _ hf).2).trans_lt
    (h.good.field.cap_trim h.good.valid.bpos h.good.valid.bsmall hv e lg hf)

theorem Active.cut (h : r.Active d) (hv : v ∈ r.z.V) :
    (r.data d).reduced v = r.altered v := by
  change r.z.extras v ∪ ((r.allLarge v).filter fun p => d v p < allow r.z.n r.z.D p) = _
  rw [filter_true_of_mem (fun p hp => h.at_large hv hp)]
  rfl

theorem Active.direct (h : r.Active d) (hv : v ∈ r.z.V) :
    (r.data d).direct v = r.switches v := by rw [Data.direct,h.cut hv]; rfl

theorem Ready.local_small (h : r.Ready) (hv : v ∈ r.z.V) (hp : p ∈ (r.small v).biUnion r.z.F) :
    p ≤ r.z.n^(200*r.z.D-100) := by
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp hp
  obtain ⟨e,le⟩ := mem_filter.mp hi
  exact (h.field.leaf_bounds (in_bands hv e) fi).2.2.1 le

theorem Ready.leaf_big (h : r.Ready) (hv : v ∈ r.z.V) (hp : p ∈ r.allLarge v) :
    r.z.n^(200*r.z.D+100) < p ∧ p ≤ r.z.n^(300*r.z.D-100) ∧
    allow r.z.n r.z.D p ≤ r.z.n^(100*r.z.D-100) := by
  obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hp
  obtain ⟨e,lg⟩ := mem_filter.mp hj
  have b := h.field.leaf_bounds (in_bands hv e) hf
  exact ⟨b.2.2.2 lg,b.2.1,h.field.allow_le (in_bands hv e) lg hf⟩

theorem Ready.separate (h : r.Ready) (hv : v ∈ r.z.V) :
    Disjoint (r.z.extras v) (r.allLarge v) := by
  apply disjoint_left.mpr
  intro p hp hx
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp hx
  obtain ⟨e,lg⟩ := mem_filter.mp hi
  exact h.valid.bigout hv hp (in_bands hv e) lg fi

end Rig

end
end Erdos1189.Dense
