import Erdos1189.DaLedger

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

def subtotal (r : Rig) (d : Choice) (v : Scope) :=
    ((r.data d).controls v).card + r.value d v

def fixed (r : Rig) (low : ℕ) :=
  let t := r.data r.z.star
  low + (t.circuits + t.markerOnly + t.gates).card +
    (∑ i ∈ t.large t.bands, t.sharedStock i).card

theorem cost_eq (r : Rig) (d : Choice) (low : ℕ) :
    r.cost low d = r.fixed low + ∑ v ∈ r.z.V, r.subtotal d v := by
  let t := r.data d
  change low+(((t.circuits+t.markerOnly+t.gates+
    (∑ v ∈ r.z.V, t.controls v))+
    (∑ i ∈ t.large t.bands, t.sharedStock i)).card + (∑ v ∈ r.z.V, r.value d v)) =
    low+(t.circuits+t.markerOnly+t.gates).card + (∑ i ∈ t.large t.bands, t.sharedStock i).card +
      ∑ v ∈ r.z.V, ((t.controls v).card + r.value d v)
  rw [Multiset.card_add,Multiset.card_add,rowsum_card,sum_add_distrib]
  omega

theorem off_eq (r : Rig) {d e : Choice} {v : Scope} (eq : d v = e v) :
    r.subtotal d v = r.subtotal e v := by
  simp only [subtotal,Data.controls,Data.directStock,Data.direct,Data.reduced,
    Data.reduction,Data.smallStock,Data.small,Data.largeStock,Data.large,Data.J,
    value,Layout.axis,data,eq]
  rfl

theorem sum_component (r : Rig) (d : Choice) :
    ∑ v ∈ r.z.V, r.component d v = r.weightSum d := by
  unfold component
  rw [←sum_filter]
  have e : r.z.V.filter (· ∈ r.paired) = r.paired := by
    ext v
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨(pair_mem h).1,h⟩⟩
  rw [e]
  rfl

theorem Active.exchange (h : r.Active d)
    (off : ∀ v ∈ r.z.V, v ∉ r.paired → d v = r.z.star v) (low : ℕ) :
    r.cost low d + r.weightSum r.z.star = r.cost low r.z.star + r.weightSum d := by
  rw [cost_eq,cost_eq,←sum_component,←sum_component,add_assoc,add_assoc,←sum_add_distrib,
    ←sum_add_distrib]
  apply congrArg (r.fixed low + ·)
  apply sum_congr rfl
  intro v hv
  by_cases q : v ∈ r.paired
  · simpa only [component,ite_eq_left q,subtotal] using h.reprice q
  simp only [component,ite_eq_right q,off_eq r (off v hv q)]

def headBand (v : Scope) := rank v
def tailBand (v : Scope) := rank (v.erase (rank v))

theorem ends (hv : v ∈ r.paired) :
    headBand v ∈ v ∧ tailBand v ∈ v ∧ headBand v ≠ tailBand v ∧
    v = {headBand v,tailBand v} := by
  have two := (pair_mem hv).2.1
  have ne : v.Nonempty := card_pos.mp (by omega)
  have f : rank v ∈ v := by simpa [rank,ne] using min'_mem v ne
  have s : (v.erase (rank v)).card = 1 := by rw [card_erase_of_mem f,two]
  have e := card_pos.mp (show 0 < (v.erase (rank v)).card by omega)
  have o : tailBand v ∈ v.erase (rank v) := by
    have rk : ∀ s : Scope, s.Nonempty → rank s ∈ s := by
      intro w hw
      simpa [rank,hw] using min'_mem w hw
    exact rk _ e
  obtain ⟨n,m⟩ := mem_erase.mp o
  have u : v.erase (rank v) = {tailBand v} := eq_singleton_iff_unique_mem.mpr
    ⟨o,fun p hp => by
      obtain ⟨a,r⟩ := card_eq_one.mp s
      rw [r,mem_singleton] at hp o
      exact hp.trans o.symm⟩
  refine ⟨f,m,n.symm,?_⟩
  exact (insert_erase f).symm.trans (congrArg (insert (rank v)) u)

theorem endpoints (hv : v ∈ r.paired) {R : Type} [CommMonoid R] (f : ℕ → R) :
    ∏ i ∈ v, f i = f (headBand v) * f (tailBand v) :=
  (prod_congr (ends hv).2.2.2 (fun _ _ => rfl)).trans (prod_pair (ends hv).2.2.1)

def leftMax (r : Rig) (v : Scope) := r.z.axis r.z.star v (headBand v) - 1
def rightMax (r : Rig) (v : Scope) := r.z.axis r.z.star v (tailBand v) - 1

theorem ticket (hv : v ∈ r.paired) :
    r.share r.z.star v = r.leftMax v * r.rightMax v := endpoints hv _

theorem max_sum (r : Rig) : r.weightSum r.z.star = ∑ v ∈ r.paired, r.leftMax v * r.rightMax v :=
  sum_congr rfl fun _ hv => ticket hv

end Rig

end
end Erdos1189.Dense
