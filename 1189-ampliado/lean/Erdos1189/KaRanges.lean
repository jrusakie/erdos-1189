import Erdos1189.KaSafe

namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

theorem Running.key_free (h : r.Running d) (k : Key) (u : (r.data d).Used k) :
    (r.data d).key k ∉ (r.data d).M ∪ (r.data d).primes := by
  obtain ⟨x,hx,a,rfl⟩ := h.origin u
  rw [←a]
  obtain ⟨_,gt,pos⟩ := h.good.locate hx
  intro z
  rcases mem_union.mp z with hm|hp
  · exact gt.not_ge (h.good.valid.fixed _ hm).2
  rcases mem_union.mp hp with hf|he
  · obtain ⟨j,hj,f⟩ := mem_biUnion.mp hf
    obtain ⟨l,_,s,b⟩ := h.good.field.leaf_bounds hj f
    rcases pos with d|e
    · exact l.not_ge (d.2.trans (Nat.pow_le_pow_right h.good.field.pos (by decide)))
    rcases le_or_gt j (200*r.z.D) with js|jb
    · exact e.1.not_ge (s js)
    · exact (b jb).not_ge e.2
  · obtain ⟨v,hv,f⟩ := mem_biUnion.mp he
    obtain ⟨_,_,u,_,e⟩ := h.good.valid.extra hv f
    exact pos.elim (fun d => e d.1) (fun d => d.1.not_ge u)

theorem SetUp.prime_bounds (h : r.SetUp) {d : Choice} (hp : p ∈ (r.data d).primes) :
    p.Prime ∧ r.z.n < p := by
  rcases mem_union.mp hp with hx|hx
  · obtain ⟨i,hi,fi⟩ := mem_biUnion.mp hx
    obtain ⟨p,e,_⟩ := h.valid.leaf hi fi
    exact ⟨p,e⟩
  obtain ⟨v,hv,e⟩ := mem_biUnion.mp hx
  obtain ⟨p,g,_⟩ := h.valid.extra hv e
  exact ⟨p,g⟩

theorem SetUp.v_size (h : r.SetUp) (hv : v ∈ r.z.V) : v.card ≤ r.z.n := by
  have := h.field.good.residual _ hv
  have := h.largeN
  omega

theorem SetUp.bands_size (h : r.SetUp) : r.bands.card ≤ r.z.n := by
  have sb : r.bands ⊆ range (600*r.z.D) := fun _ hi => mem_range.mpr (h.small_index hi)
  have := h.largeN
  exact (card_le_card sb).trans (by rw [card_range]; omega)

theorem SetUp.slots (h : r.SetUp) (hv : v ∈ r.z.V) :
    2 * ((∑ i ∈ r.small v, (r.A v 0 i - (r.z.F i).card)) +
          (∑ i ∈ r.large v, ∑ j ∈ range (600*r.z.D), (r.B i j - r.m i)) +
          (r.switches v).card) < r.G v := by
  have n0 := h.field.pos
  have n := h.largeN
  have D := h.ge
  have ge := (h.high.gbounds _ hv).2.1
  let L := 200*r.z.D-9
  have a : ∑ i ∈ r.small v, (r.A v 0 i - (r.z.F i).card) ≤ r.z.n^(L+2) := by
    refine (sum_le_sum (g:=fun _ => r.z.n^L) (fun i hi =>
      (Nat.sub_le ..).trans (h.ab hv (mem_filter.mp hi).1).2.2)).trans ?_
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,pow_add,mul_comm (r.z.n^L)]
    exact Nat.mul_le_mul_right _ (((card_le_card (filter_subset ..)).trans
      (h.v_size hv)).trans (Nat.le_self_pow (by decide) _))
  have b : ∑ i ∈ r.large v, ∑ j ∈ range (600*r.z.D), (r.B i j-r.m i) ≤ r.z.n^(L+2) := by
    have e (i) (hi : i ∈ r.large v) :
        ∑ j ∈ range (600*r.z.D), (r.B i j-r.m i) ≤ r.z.n^4 := by
      refine (sum_le_sum (g:=fun _ => r.z.n^3) (fun j hj => (Nat.sub_le ..).trans
        (h.digit (in_bands hv (mem_filter.mp hi).1) (mem_range.mp hj)).2.2)).trans ?_
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_range,pow_succ' _ 3]
      exact Nat.mul_le_mul_right _ (by omega)
    refine (sum_le_sum e).trans ?_
    rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    refine (Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans (h.v_size hv))).trans ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right n0 (by unfold L; omega)
  have c : (r.switches v).card ≤ r.z.n^(L+2) :=
    (h.sw_count hv).trans (Nat.pow_le_pow_right n0 (by unfold L; omega))
  apply lt_of_le_of_lt _ ge
  calc
    _ ≤ 6*r.z.n^(L+2) := by omega
    _ ≤ r.z.n^(L+2+1) := by rw [pow_succ' _ (L+2)]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ r.z.n^(200*r.z.D-6) := Nat.pow_le_pow_right n0 (by unfold L; omega)

end Rig
end
end Erdos1189.Dense
