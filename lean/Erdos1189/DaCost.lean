import Erdos1189.DaCostCycle

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

def other (r : Rig) (d : Choice) : Stock :=
  let t := r.data d
  t.circuits + t.markerOnly + t.gates +
    (∑ v ∈ t.V, t.controls v) + (∑ i ∈ t.large t.bands, t.sharedStock i)

theorem Active.pay (h : r.Active d) :
    Pay r.z.n r.z.M (600*r.z.D-2) (600*r.z.D-2) (r.other d) := by
  have n2 := h.good.field.scale
  have p := h.good.field.pos
  have ge := h.good.ge
  have v := h.good.largeN
  let K := 600*r.z.D-12
  have a := (h.good.pay_circuits d).add ((h.good.pay_marker d).up p (by decide) (by decide)) n2
  have b := h.good.pay_gates d
  have c := Pay.many (I:=r.z.V) (fun v hv => h.pay_controls hv) (by omega)
  have e := Pay.many (I:=r.large r.bands) (fun i hi => h.good.pay_shared d hi)
    ((card_le_card (filter_subset ..)).trans h.good.bands_size)
  have t := (a.up (c:=K) (e:=K) p (by unfold K; omega) (by unfold K; omega)).add
    (b.up p (by unfold K; omega) (by unfold K; omega)) n2
  have u := t.add (c.up p (by unfold K; omega) (by unfold K; omega)) n2
  have w := u.add (e.up p (by unfold K; omega) (by unfold K; omega)) n2
  exact w.up p (by unfold K; omega) (by unfold K; omega)

theorem Active.afford (h : r.Active d) :
    Affordable r.z.n r.z.M r.z.height (r.other d) := by
  intro S hs
  obtain ⟨⟨up,sm⟩,le⟩ := h.pay.charge _ hs
  refine ⟨up,sm,?_⟩
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ le).trans ?_
  rw [←pow_succ']
  exact Nat.pow_le_pow_right h.good.field.pos (by have := h.good.ge; omega)

theorem Ready.readers (h : r.Ready) (d : Choice) (hv : v ∈ r.z.V) :
    ∃ S, r.z.n ≤ (r.other d).count S := by
  let S := insert (r.G v) r.z.M
  have step : r.z.n ≤ (r.G v-1) := by have := (h.gate hv).2.1; omega
  have l : r.z.n ≤ ((r.data d).gates).count S := by
    rw [Data.gates,rowsum_count]
    apply step.trans
    have e : (block S (r.G v-1)).count S = r.G v-1 := Multiset.count_replicate_self ..
    exact e.ge.trans (single_le_sum (f:=fun a =>
      (block (insert (r.G a) r.z.M) (r.G a-1)).count S) (fun _ _ => Nat.zero_le _) hv)
  refine ⟨S,?_⟩
  simp only [other,Multiset.count_add]
  omega

theorem plan_eq (r : Rig) (d : Choice) :
    (r.data d).plan = r.other d + (r.z.allGoods d).map Prod.fst := by
  simp only [Layout.allGoods,rowsum_map]
  rfl

def cost (r : Rig) (low : ℕ) (d : Choice) := low + ((r.other d).card + r.z.total d)

theorem Active.lowCost (h : r.Active d) (low : ℕ) (l : low ≤ r.z.n^2) :
    r.z.total d ≤ r.cost low d ∧
      r.cost low d ≤ r.z.total d + r.z.n^(600*r.z.D-1) := by
  have D := h.good.ge
  have bound := h.pay.size
  have s := l.trans (Nat.pow_le_pow_right h.good.field.pos (by omega : 2 ≤ 600*r.z.D-2))
  have p : 2*r.z.n^(600*r.z.D-2) ≤ r.z.n^(600*r.z.D-1) := by
    refine (Nat.mul_le_mul_right _ h.good.field.scale).trans ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right h.good.field.pos (by omega)
  unfold cost
  omega

def Transfer (z : Layout) (low : ℕ) : Prop :=
  ∀ G : Goods, Fits z.n z.M (lowN z.n z.M) z.height G →
    ReadsLow (lowN z.n z.M) G → Critical (G.map Prod.fst) →
    ∃ A, IsIrreducibleCoveringSet A ∧ A.card = low + G.card ∧ ∀ a ∈ A, a ≤ z.height

theorem Active.build (h : r.Active d) (m : r.z.V.Nonempty)
    (reserve : Reserve r.z.n r.z.M r.z.height) (tr : Transfer r.z a)
    (critical : ∀ t : Dc.Data, t.Sound → Critical t.plan) :
    ∃ A, IsIrreducibleCoveringSet A ∧ A.card = r.cost a d ∧ ∀ x ∈ A, x ≤ r.z.height := by
  obtain ⟨v,hv⟩ := m
  obtain ⟨G,eq,fit,read⟩ := h.fit.merge h.afford reserve (h.good.readers d hv)
  have cc := critical _ h.sound
  rw [plan_eq,←eq] at cc
  obtain ⟨A,ok,c,b⟩ := tr G fit read cc
  have e := congrArg Multiset.card eq
  rw [Multiset.card_map,Multiset.card_add,Multiset.card_map,h.fit.cost] at e
  exact ⟨A,ok,c.trans (congrArg (a+·) e),b⟩

end Rig

end
end Erdos1189.Dense
