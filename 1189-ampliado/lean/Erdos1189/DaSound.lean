import Erdos1189.DaFibers

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

theorem Ready.band_card (h : r.Ready) (hi : i ∈ r.bands) :
    (r.z.F i).card ≤ r.z.n^(300*r.z.D-100) := by
  have sub : r.z.F i ⊆ Icc 1 (r.z.n^(300*r.z.D-100)) :=
    fun p hp => mem_Icc.mpr ⟨(h.field.part hp).2.pos,(h.field.leaf_bounds hi hp).2.1⟩
  simpa using card_le_card sub

theorem Ready.band_small (h : r.Ready) (hi : i ∈ r.bands) (e : i ≤ 200*r.z.D) :
    (r.z.F i).card ≤ r.z.n^(200*r.z.D-100) := by
  have sub : r.z.F i ⊆ Icc 1 (r.z.n^(200*r.z.D-100)) :=
    fun p hp => mem_Icc.mpr ⟨(h.field.part hp).2.pos,(h.field.leaf_bounds hi hp).2.2.1 e⟩
  simpa using card_le_card sub

theorem Active.sm_ok (h : r.Active d) (hv : v ∈ r.z.V) (hi : i ∈ r.small v) :
    (r.z.F i).card < r.A v 0 i ∧ ∀ p ∈ r.z.F i,
      2*p < r.A v 1 p ∧ d v p < p := by
  obtain ⟨e,le⟩ := mem_filter.mp hi
  have bi := in_bands hv e
  have ge := h.good.ge
  refine ⟨lt_of_le_of_lt (h.good.band_small bi le)
    ((Nat.pow_le_pow_right h.good.field.pos (by omega)).trans_lt (h.good.ab hv e).2.1),?_⟩
  intro p hp
  refine ⟨?_,lt_of_le_of_lt (h.fit.offer.amounts _ hv _ e _ hp).2
    (h.good.field.cap_small h.good.valid.bpos hv e hp)⟩
  have a := (h.good.local_address hv (mem_biUnion.mpr ⟨i,hi,hp⟩)).2.1
  apply lt_of_le_of_lt _ a
  refine (Nat.mul_le_mul h.good.field.scale ((h.good.field.leaf_bounds bi hp).2.2.1 le)).trans ?_
  rw [←pow_succ']
  exact Nat.pow_le_pow_right h.good.field.pos (by omega)

theorem Ready.lg_ok (h : r.Ready) (hi : i ∈ r.large r.bands) :
    (r.z.F i).card = r.m i ^ (600*r.z.D) ∧ 0 < r.m i ∧
    (∀ j < 600*r.z.D, r.m i < r.B i j) ∧ ∀ p ∈ r.z.F i,
      8*(600*r.z.D)*allow r.z.n r.z.D p < p ∧ 4*(600*r.z.D) < p := by
  obtain ⟨e,lg⟩ := mem_filter.mp hi
  obtain ⟨eq,pos,le⟩ := h.grid i e
  refine ⟨eq,pos,fun j hj => le.trans_lt ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt
    (h.digit e hj).2.1),?_⟩
  intro p hp
  have ge := h.ge
  have n := h.largeN
  have t := (h.field.leaf_bounds e hp).2.2.2 lg
  have b : 8*(600*r.z.D) ≤ r.z.n^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  constructor
  · apply lt_of_le_of_lt _ t
    refine (Nat.mul_le_mul b (h.field.allow_le e lg hp)).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right h.field.pos (by omega)
  · exact lt_of_le_of_lt (show 4*(600*r.z.D) ≤ r.z.n^2 by omega)
      ((Nat.pow_le_pow_right h.field.pos (by omega)).trans_lt t)

theorem Active.sound (h : r.Active d) : (r.data d).Sound := by
  have b := h.good
  have e := b.field
  refine ⟨e.good,b.valid.cycles,b.valid.ample.le,fun _ hp => (b.valid.fixed _ hp).1.two_le,
    fun _ hp => (b.prime_bounds hp).1.two_le,?_,h.key_inj,h.key_free,?_,e.haveLeaf,
    fun _ hv _ hw _ hs _ ht ht' => e.anti hv hw hs ht ht',
    fun _ hv _ hi _ hp => e.extend hv hi hp,fun _ _ _ a => e.assembly a,
    fun _ hv _ hs => h.fit.count hv hs,fun _ hv _ hs _ ht => h.fit.read hv hs ht,
    fun _ hv _ hp => h.fit.used hv hp,fun _ hv _ hw r => b.valid.ordered hv hw r,?_,
    fun _ hv _ hi _ hp => (h.fit.offer.amounts _ hv _ hi _ hp).1,?_,
    fun _ hv _ hi => h.sm_ok hv hi,fun _ hi => b.lg_ok hi,?_,
    fun _ hv _ hc => h.direct_ok hv hc,?_⟩
  · exact disjoint_left.mpr fun p hp hx => (b.prime_bounds hx).2.not_ge (b.valid.fixed _ hp).2
  · exact fun _ _ _ _ ne => disjoint_left.mpr fun _ hp hq => ne (e.index hp hq)
  · intro v hv
    apply disjoint_left.mpr
    intro p hp hx
    obtain ⟨i,hi,f⟩ := mem_biUnion.mp hx
    obtain ⟨a,c⟩ := mem_filter.mp hi
    exact b.valid.bigout hv hp a c f
  · intro v hv
    rw [h.direct hv]
    exact b.slots hv
  · exact fun _ hv _ hi _ hp => (h.at_large hv (mem_biUnion.mpr ⟨_,hi,hp⟩)).le
  · apply load_bound (t:=r.data d) e b.avg b.rows
    exact fun _ hv _ hs _ hp => (Nat.mul_le_mul_left _ (h.fit.offer.fit hv hs)).trans
      (e.room_lt hv hs hp).le

end Rig

end
end Erdos1189.Dense
