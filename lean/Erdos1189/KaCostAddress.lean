import Erdos1189.KaSpace

namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

theorem SetUp.gate (h : r.SetUp) (hv : v ∈ r.z.V) :
    Site r.z.n (200*r.z.D+1) (r.G v) :=
  by
    obtain ⟨pr,l,u⟩ := h.high.gbounds _ hv
    have := h.ge
    exact ⟨pr,(Nat.le_self_pow (by omega : 200*r.z.D-6 ≠ 0) _).trans_lt l,
      u.trans (Nat.pow_le_pow_right h.field.pos (by omega))⟩

theorem SetUp.j_size (h : r.SetUp) (d : Choice) : (range (r.data d).J).card ≤ r.z.n := by
  rw [card_range]
  change 600*r.z.D ≤ r.z.n
  have := h.largeN
  omega

theorem SetUp.pay_large (h : r.SetUp) (d : Choice) (hv : v ∈ r.z.V) (hi : i ∈ r.large v) :
    Pay r.z.n (shelf r.z.n r.z.D r.z.M) (600*r.z.D-16) (600*r.z.D-16) ((r.data d).largeStock v i) := by
  have e := (mem_filter.mp hi).1
  have D := h.ge
  have each (j) (hj : j ∈ range (r.data d).J) : Pay r.z.n (shelf r.z.n r.z.D r.z.M) 3 (200*r.z.D+1+3+3)
      (block {r.G v,r.B i j} (r.B i j-r.m i)) := by
    have a := (h.digit (in_bands hv e) (mem_range.mp hj)).site (by decide)
    exact Pay.pair (a:=200*r.z.D+1) (b:=3) (c:=3) (h.gate hv) a ((Nat.sub_le ..).trans a.2.2)
  exact (Pay.many each (h.j_size d)).up h.field.pos (by omega) (by omega)

theorem SetUp.pay_small (h : r.SetUp) (d : Choice) (hv : v ∈ r.z.V)
    (hi : i ∈ r.small v) :
    Pay r.z.n (shelf r.z.n r.z.D r.z.M) (600*r.z.D-16) (600*r.z.D-16) ((r.data d).smallStock v i) := by
  have D := h.ge
  obtain ⟨e,sm⟩ := mem_filter.mp hi
  have hs := h.field.scale
  have pn := h.field.pos
  have A := (h.ab hv e).site (by omega)
  have f := h.band_small (in_bands hv e) sm
  let L := 200*r.z.D-9
  let W := fun (p : ℕ) => block {r.A v 0 i, r.A v 1 p} (r.A v 1 p-1) +
                    block {r.A v 1 p, p} (p-d v p)
  have tail (p) (hp : p ∈ r.z.F i) :
      Pay r.z.n (shelf r.z.n r.z.D r.z.M) (L+1) (L+L+L+1) (W p) := by
    have q := (h.local_address hv (mem_biUnion.mpr ⟨i,hi,hp⟩)).site (by omega)
    have t : Site r.z.n L p := by
      obtain ⟨pr,l,_⟩ := h.valid.leaf (in_bands hv e) hp
      exact ⟨pr,l,((h.field.leaf_bounds (in_bands hv e) hp).2.2.1 sm).trans
        (Nat.pow_le_pow_right pn (by unfold L; omega))⟩
    exact Pay.add (Pay.pair A q ((Nat.sub_le ..).trans q.2.2))
      (Pay.pair q t ((Nat.sub_le ..).trans t.2.2)) hs
  have ij : Set.InjOn (r.A v 1) (r.z.F i) := by
    intro p hp q hq eq
    exact (h.high.ainj _ hv 1 (by decide)
      _ ((h.field.leaf_bounds (in_bands hv e) hp).2.2.1 sm) _ hv 1 (by decide)
      _ ((h.field.leaf_bounds (in_bands hv e) hq).2.2.1 sm) eq).2.2
  have anchor (p) (_ : p ∈ r.z.F i) (T) (ht : T ∈ W p) :
      T.card ≤ 2 ∧ r.A v 1 p ∈ T := by
    rcases Multiset.mem_add.mp ht with t|t
    · exact ⟨(pair_anchor t).1,(pair_anchor t).2.2⟩
    exact ⟨(pair_anchor t).1,(pair_anchor t).2.1⟩
  have rest := Pay.sparse tail hs f _ ij anchor
  have one := Pay.pair (M:=shelf r.z.n r.z.D r.z.M) (h.gate hv) A ((Nat.sub_le _ (r.z.F i).card).trans A.2.2)
  let K := 600*r.z.D-17
  have uw := one.up (c:=K) (e:=K) pn (by unfold K; omega) (by unfold K; omega)
  have ur := rest.up (c:=K) (e:=K) pn (by unfold K L; omega) (by unfold K L; omega)
  exact (uw.add ur hs).up pn (by unfold K; omega) (by unfold K; omega)

end Rig
end
end Erdos1189.Dense
