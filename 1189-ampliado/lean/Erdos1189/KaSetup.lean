import Erdos1189.KaMerge
import Erdos1189.KaBill
import Erdos1189.DaCover

/-! The same rig, with gates moved six bands down so that a control
can be added above them. No bound on the product of the markers
is imposed. Only the hypotheses actually used for the leaves,
controls, quotas and adjustment survive from DaRig. -/
namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

structure TypeSupply (n D : ℕ) (V : Pattern) (G : BandSet → ℕ)
    (A : BandSet → ℕ → ℕ → ℕ) : Prop where
  gbounds : ∀ v ∈ V, Nat.Prime (G v) ∧ n^(200*D-6) < G v ∧ G v ≤ n^(200*D-5)
  ginj : ∀ v ∈ V, ∀ w ∈ V, G v = G w → v = w
  abounds : ∀ v ∈ V, ∀ m < 4, ∀ i ≤ n^(200*D-100),
    Nat.Prime (A v m i) ∧ n^(200*D-10) < A v m i ∧ A v m i ≤ n^(200*D-9)
  ainj : ∀ v ∈ V, ∀ m < 4, ∀ i ≤ n^(200*D-100),
    ∀ w ∈ V, ∀ r < 4, ∀ j ≤ n^(200*D-100), A v m i = A w r j → v = w ∧ m = r ∧ i = j

namespace Rig
variable (r : Rig)

def activeData (d : Choice) : Dc.Data :=
  { r.data d with l := 1, f := fun _ => r.z.Q }

theorem active_marks (d : Choice) : (r.activeData d).M = r.z.Q := by
  simp [activeData,Data.M,markers]

structure SetUp : Prop where
  valid : r.z.Admits
  grid : ∀ i ∈ r.bands, (r.z.F i).card = r.m i ^ (600*r.z.D) ∧ 0 < r.m i ∧ r.m i ≤ r.z.n
  low : BSupply r.z.n r.z.D r.B
  high : TypeSupply r.z.n r.z.D r.z.V r.G r.A
  indices : reserved r.z.D r.B ⊆ r.z.L
  largeN : 600*r.z.D + r.z.V.card + 100 ≤ r.z.n
  avg : ∀ i ∈ r.bands, (∑ p ∈ r.z.F i, (p:ℝ)⁻¹) ≤ 2
  rows : r.z.V.card * (50*(600*r.z.D))^(600*r.z.D) ≤ r.z.n

structure Running (d : Choice) : Prop where
  good : r.SetUp
  fit : r.z.Taken d

variable {r : Rig} {d : Choice} {v S : Scope} {i p : ℕ}

theorem SetUp.field (h : r.SetUp) : Layer r.z.n r.z.D r.z.V r.z.F := h.valid.fields

theorem SetUp.ge (h : r.SetUp) : 100 ≤ r.z.D := h.field.good.large

theorem SetUp.cap (h : r.SetUp) : r.Running r.z.star := ⟨h,h.valid.full⟩

theorem SetUp.small_index (h : r.SetUp) (hi : i ∈ r.bands) : i < 600*r.z.D :=
  by have := h.field.good.range hi; omega

theorem Running.at_large (h : r.Running d) (hv : v ∈ r.z.V) (hp : p ∈ r.allLarge v) :
    d v p < allow r.z.n r.z.D p := by
  obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hp
  obtain ⟨e,lg⟩ := mem_filter.mp hj
  exact ((h.fit.offer.amounts _ hv _ e _ hf).2).trans_lt
    (h.good.field.cap_trim h.good.valid.bpos h.good.valid.bsmall hv e lg hf)

theorem Running.cut (h : r.Running d) (hv : v ∈ r.z.V) :
    (r.data d).reduced v = r.altered v := by
  change r.z.extras v ∪ ((r.allLarge v).filter fun p => d v p < allow r.z.n r.z.D p) = _
  rw [filter_true_of_mem (fun p hp => h.at_large hv hp)]
  rfl

theorem Running.direct (h : r.Running d) (hv : v ∈ r.z.V) :
    (r.data d).direct v = r.switches v := by rw [Data.direct,h.cut hv]; rfl

theorem SetUp.local_small (h : r.SetUp) (hv : v ∈ r.z.V) (hp : p ∈ (r.small v).biUnion r.z.F) :
    p ≤ r.z.n^(200*r.z.D-100) := by
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp hp
  obtain ⟨e,le⟩ := mem_filter.mp hi
  exact (h.field.leaf_bounds (in_bands hv e) fi).2.2.1 le

theorem SetUp.leaf_big (h : r.SetUp) (hv : v ∈ r.z.V) (hp : p ∈ r.allLarge v) :
    r.z.n^(200*r.z.D+100) < p ∧ p ≤ r.z.n^(300*r.z.D-100) ∧
    allow r.z.n r.z.D p ≤ r.z.n^(100*r.z.D-100) := by
  obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hp
  obtain ⟨e,lg⟩ := mem_filter.mp hj
  have b := h.field.leaf_bounds (in_bands hv e) hf
  exact ⟨b.2.2.2 lg,b.2.1,h.field.allow_le (in_bands hv e) lg hf⟩

theorem SetUp.separate (h : r.SetUp) (hv : v ∈ r.z.V) :
    Disjoint (r.z.extras v) (r.allLarge v) := by
  apply disjoint_left.mpr
  intro p hp hx
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp hx
  obtain ⟨e,lg⟩ := mem_filter.mp hi
  exact h.valid.bigout hv hp (in_bands hv e) lg fi

end Rig

end
end Erdos1189.Dense
