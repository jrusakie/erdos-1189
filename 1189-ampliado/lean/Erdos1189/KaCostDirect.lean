import Erdos1189.KaCostAddress

namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

theorem Running.pay_direct (h : r.Running d) (hv : v ∈ r.z.V) :
    Pay r.z.n (shelf r.z.n r.z.D r.z.M) (600*r.z.D-15) (600*r.z.D-15) ((r.data d).directStock v) := by
  have D := h.good.ge
  have pn := h.good.field.pos
  have n2 := h.good.field.scale
  let L := 200*r.z.D-9
  let K := 600*r.z.D-16
  have upper (a) (ha : a ∈ r.switches v) :
      Pay r.z.n (shelf r.z.n r.z.D r.z.M) L (200*r.z.D+1+L+L) (block {r.G v,a} (a-1)) := by
    have e := (h.good.sw hv ha).site (by omega)
    exact Pay.pair (a:=200*r.z.D+1) (b:=L) (c:=L) (h.good.gate hv) e
      ((Nat.sub_le ..).trans e.2.2)
  have cut := Pay.sparse upper n2 (h.good.sw_count hv) id (fun _ _ _ _ e => e)
    (fun _ _ _ hs => ⟨(pair_anchor hs).1,(pair_anchor hs).2.2⟩)
  have lower (p) (hp : p ∈ r.altered v) :
      Pay r.z.n (shelf r.z.n r.z.D r.z.M) (200*r.z.D-100) (L+(400*r.z.D-200))
        (block {r.settings v p,p} ((r.data d).reduction v p)) := by
    have e := (h.good.sw hv (mem_image_of_mem (r.settings v) hp)).site (by omega)
    obtain ⟨a,b⟩ := h.good.reduction_bound d hv hp
    have pr := h.good.altered hv hp
    exact Pay.mixed (a:=L) (b:=300*r.z.D-100) (e:=400*r.z.D-200) e pr a b
  have size : (r.altered v).card ≤ r.z.n^(300*r.z.D-100) := by
    have sub : r.altered v ⊆ Icc 1 (r.z.n^(300*r.z.D-100)) :=
      fun p hp => mem_Icc.mpr ⟨(h.good.altered hv hp).1.pos,(h.good.altered hv hp).2.2⟩
    simpa using card_le_card sub
  have cr := Pay.sparse lower n2 size id (fun _ _ _ _ e => e)
    (fun _ _ _ hs => ⟨(pair_anchor hs).1,(pair_anchor hs).2.2⟩)
  have a := cut.up (c:=K) (e:=K) pn (by unfold K L; omega) (by unfold K L; omega)
  have b := cr.up (c:=K) (e:=K) pn (by unfold K; omega) (by unfold K L; omega)
  rw [Data.directStock,h.direct hv,h.cut hv]
  exact (a.add b n2).up pn (by unfold K; omega) (by unfold K; omega)

theorem Running.pay_controls (h : r.Running d) (hv : v ∈ r.z.V) :
    Pay r.z.n (shelf r.z.n r.z.D r.z.M) (600*r.z.D-13) (600*r.z.D-13) ((r.data d).controls v) := by
  have h₁ := Pay.many (fun i hi => h.good.pay_small d hv hi)
    ((card_le_card (filter_subset ..)).trans (h.good.v_size hv))
  have h₂ := Pay.many (fun i hi => h.good.pay_large d hv hi)
    ((card_le_card (filter_subset ..)).trans (h.good.v_size hv))
  have n2 := h.good.field.scale
  have n0 := h.good.field.pos
  have D := h.good.ge
  have t := h₁.add h₂ n2
  exact (t.add ((h.pay_direct hv).up n0 (by omega) (by omega)) n2).up n0 (by omega) (by omega)

theorem SetUp.pay_shared (h : r.SetUp) (d : Choice) (hi : i ∈ r.large r.bands) :
    Pay r.z.n (shelf r.z.n r.z.D r.z.M) (600*r.z.D-13) (600*r.z.D-13) ((r.data d).sharedStock i) := by
  have D := h.ge
  have e := (mem_filter.mp hi).1
  let L := 300*r.z.D-100
  let W := fun (p : ℕ) (j : ℕ) => block {r.B i j,p} ((r.data d).digitQuota p j)
  have middle (p) (hp : p ∈ r.z.F i) (j) (hj : j ∈ range (r.data d).J) :
      Pay r.z.n (shelf r.z.n r.z.D r.z.M) (L+1) (3+L+(L+1)) (W p j) := by
    have B := (h.digit e (mem_range.mp hj)).site (by decide)
    obtain ⟨pr,l,_⟩ := h.valid.leaf e hp
    have P := (h.field.leaf_bounds e hp).2.1
    have hi : p+1 ≤ r.z.n^(L+1) := by
      rw [pow_succ']
      refine (show p+1 ≤ 2*r.z.n^L by unfold L; omega).trans
        (Nat.mul_le_mul_right _ h.field.scale)
    apply Pay.pair (a:=3) (b:=L) (c:=L+1) B ⟨pr,l,P⟩
    apply le_trans _ hi
    rw [Data.digitQuota]
    exact Nat.add_le_add ((Nat.div_le_self ..).trans (Nat.sub_le ..)) (by split <;> decide)
  have one p hp := Pay.many (middle p hp) (h.j_size d)
  have cost := Pay.sparse one h.field.scale (h.band_card e) id (fun _ _ _ _ he => he)
    (by intro p hp S hs
        obtain ⟨j,hj,hx⟩ := mem_rowsum.mp hs
        exact ⟨(pair_anchor hx).1,(pair_anchor hx).2.2⟩)
  exact cost.up h.field.pos (by unfold L; omega) (by unfold L; omega)

end Rig
end
end Erdos1189.Dense
