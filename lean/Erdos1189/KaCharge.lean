import Erdos1189.KaCostDirect

/-! Charges for an arbitrary selector with the requisite height slack.
The stock W is held fixed during the change to the terminal quotas. -/
namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {W : Stock}

def Small (r : Rig) (W : Stock) :=
  Pay r.z.n (shelf r.z.n r.z.D r.z.M) (600*r.z.D-6) (600*r.z.D-6) W

def side (r : Rig) (W : Stock) (d : Choice) : Stock :=
  let t := r.data d
  W + (∑ v ∈ t.V, t.controls v) + (∑ i ∈ t.large t.bands, t.sharedStock i)

theorem Running.pay (h : r.Running d) (w : r.Small W) :
    Pay r.z.n (shelf r.z.n r.z.D r.z.M) (600*r.z.D-2) (600*r.z.D-2) (r.side W d) := by
  have n2 := h.good.field.scale
  have p := h.good.field.pos
  have ge := h.good.ge
  have v := h.good.largeN
  have c := Pay.many (I:=r.z.V) (fun v hv => h.pay_controls hv) (by omega)
  have e := Pay.many (I:=r.large r.bands) (fun i hi => h.good.pay_shared d hi)
    ((card_le_card (filter_subset ..)).trans h.good.bands_size)
  have u := Pay.add w (c.up p (by omega) (by omega)) n2
  exact (u.add (e.up p (by omega) (by omega)) n2).up p (by omega) (by omega)

theorem Running.afford (h : r.Running d) (w : r.Small W) :
    Affordable r.z.n (shelf r.z.n r.z.D r.z.M) r.z.height (r.side W d) := by
  intro S hs
  obtain ⟨⟨up,sm⟩,le⟩ := (h.pay w).charge _ hs
  refine ⟨up,sm,?_⟩
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ le).trans ?_
  rw [←pow_succ']
  exact Nat.pow_le_pow_right h.good.field.pos (by have := h.good.ge; omega)

def price (r : Rig) (W : Stock) (low : ℕ) (d : Choice) :=
  low + ((r.side W d).card + r.z.total d)

theorem Running.lowCost (h : r.Running d) (w : r.Small W) (low : ℕ) (l : low ≤ r.z.n^2) :
    r.z.total d ≤ r.price W low d ∧
      r.price W low d ≤ r.z.total d + r.z.n^(600*r.z.D-1) := by
  have D := h.good.ge
  have bound := (h.pay w).size
  have s := l.trans (Nat.pow_le_pow_right h.good.field.pos (by omega : 2 ≤ 600*r.z.D-2))
  have p : 2*r.z.n^(600*r.z.D-2) ≤ r.z.n^(600*r.z.D-1) := by
    refine (Nat.mul_le_mul_right _ h.good.field.scale).trans ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right h.good.field.pos (by omega)
  unfold price
  omega

theorem price_eq (r : Rig) (W : Stock) (d : Choice) (low : ℕ) :
    r.price W low d =
      low + W.card + (∑ i ∈ r.large r.bands, (r.data r.z.star).sharedStock i).card +
      ∑ v ∈ r.z.V, r.subtotal d v := by
  let shared := (∑ i ∈ r.large r.bands, (r.data r.z.star).sharedStock i)
  let t := r.data d
  change low + ((W + (∑ v ∈ r.z.V, t.controls v) + shared).card +
      (∑ v ∈ r.z.V, r.value d v)) =
    low + W.card + shared.card + ∑ v ∈ r.z.V, ((t.controls v).card + r.value d v)
  rw [Multiset.card_add,Multiset.card_add,rowsum_card,sum_add_distrib]
  omega

end Rig
end
end Erdos1189.Dense
