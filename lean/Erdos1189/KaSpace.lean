import Erdos1189.KaFibers

namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

theorem SetUp.band_card (h : r.SetUp) (hi : i ∈ r.bands) :
    (r.z.F i).card ≤ r.z.n^(300*r.z.D-100) := by
  have sub : r.z.F i ⊆ Icc 1 (r.z.n^(300*r.z.D-100)) :=
    fun p hp => mem_Icc.mpr ⟨(h.field.part hp).2.pos,(h.field.leaf_bounds hi hp).2.1⟩
  simpa using card_le_card sub

theorem SetUp.band_small (h : r.SetUp) (hi : i ∈ r.bands) (e : i ≤ 200*r.z.D) :
    (r.z.F i).card ≤ r.z.n^(200*r.z.D-100) := by
  have sub : r.z.F i ⊆ Icc 1 (r.z.n^(200*r.z.D-100)) :=
    fun p hp => mem_Icc.mpr ⟨(h.field.part hp).2.pos,(h.field.leaf_bounds hi hp).2.2.1 e⟩
  simpa using card_le_card sub

theorem Running.sm_ok (h : r.Running d) (hv : v ∈ r.z.V) (hi : i ∈ r.small v) :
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

theorem SetUp.lg_ok (h : r.SetUp) (hi : i ∈ r.large r.bands) :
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

end Rig
end
end Erdos1189.Dense
