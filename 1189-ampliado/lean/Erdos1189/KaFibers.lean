import Erdos1189.KaRanges

namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

theorem SetUp.altered (h : r.SetUp) (hv : v ∈ r.z.V) (hp : p ∈ r.altered v) :
    p.Prime ∧ r.z.n < p ∧ p ≤ r.z.n^(300*r.z.D-100) := by
  rcases mem_union.mp hp with he|hl
  · obtain ⟨pr,l,u,_⟩ := h.valid.extra hv he
    exact ⟨pr,l,u.trans (Nat.pow_le_pow_right h.field.pos (by omega))⟩
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp hl
  have bi := in_bands hv (mem_filter.mp hi).1
  obtain ⟨pr,l,_⟩ := h.valid.leaf bi fi
  exact ⟨pr,l,(h.field.leaf_bounds bi fi).2.1⟩

theorem SetUp.reduction_bound (h : r.SetUp) (d : Choice) (hv : v ∈ r.z.V)
    (hp : p ∈ r.altered v) :
    (r.data d).reduction v p ≤ r.z.n^(200*r.z.D-100) ∧
    p*(r.data d).reduction v p ≤ r.z.n^(400*r.z.D-200) := by
  change (if p ∈ r.z.extras v then p-1 else allow r.z.n r.z.D p - d v p) ≤ _ ∧
    p*(if p ∈ r.z.extras v then p-1 else allow r.z.n r.z.D p - d v p) ≤ _
  have g := h.ge
  by_cases e : p ∈ r.z.extras v
  · simp only [e,↓reduceIte]
    have up := (h.valid.extra hv e).2.2.1
    have low := (Nat.sub_le p 1).trans up
    exact ⟨low,(Nat.mul_le_mul up low).trans (by rw [←pow_add]; exact Nat.pow_le_pow_right h.field.pos (by omega))⟩
  simp only [e,↓reduceIte]
  have hl := h.leaf_big hv ((mem_union.mp hp).resolve_left e)
  constructor
  · exact (Nat.sub_le ..).trans (hl.2.2.trans (Nat.pow_le_pow_right h.field.pos (by omega)))
  · exact (Nat.mul_le_mul_left p (Nat.sub_le ..)).trans
      ((Nat.mul_div_le ..).trans (Nat.pow_le_pow_right h.field.pos (by omega)))

theorem SetUp.share (h : r.SetUp) (d : Choice) (hv : v ∈ r.z.V) (hc : a ∈ r.switches v) :
    (∑ p ∈ (r.altered v).filter (fun p => r.settings v p = a),
        (r.data d).reduction v p) ≤ r.z.n^(200*r.z.D-100) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  let T := (r.altered v).filter (fun q => r.settings v q = r.settings v p)
  have he (q : ℕ) (hq : q ∈ T) : r.param v q = r.param v p :=
    (h.eq hv hv (mem_filter.mp hq).1 hp (mem_filter.mp hq).2).2
  by_cases e : p ∈ r.z.extras v
  · have eq : T = {p} := by
      ext q
      rw [mem_singleton]
      constructor
      · intro hq
        have eq := he q hq
        by_cases f : q ∈ r.z.extras v
        · simpa [param,e,f] using eq
        simp [param,e,f] at eq
      · rintro rfl
        exact mem_filter.mpr ⟨hp,rfl⟩
    change (∑ q ∈ T, (r.data d).reduction v q) ≤ _
    rw [eq,sum_singleton]
    exact (h.reduction_bound d hv hp).1
  have hf (q : ℕ) (hq : q ∈ T) : q ∉ r.z.extras v ∧
      q/r.z.n^(100*r.z.D) = p/r.z.n^(100*r.z.D) := by
    have eq := he q hq
    by_cases f : q ∈ r.z.extras v
    · simp [param,e,f] at eq
    exact ⟨f,by simpa [param,e,f] using eq⟩
  have ht : T.card ≤ r.z.n^(100*r.z.D) := by
    refine (card_le_card ?_).trans (card_fiber_div (r.altered v) (p/r.z.n^(100*r.z.D))
        (pow_pos h.field.pos _))
    exact fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,(hf q hq).2⟩
  have b (q : ℕ) (hq : q ∈ T) : (r.data d).reduction v q ≤ r.z.n^(100*r.z.D-100) := by
    have f := (hf q hq).1
    have a := (h.leaf_big hv ((mem_union.mp (mem_filter.mp hq).1).resolve_left f)).2.2
    change (if q ∈ r.z.extras v then q-1 else allow r.z.n r.z.D q - d v q) ≤ _
    rw [ite_eq_right f]
    exact (Nat.sub_le ..).trans a
  refine (sum_le_sum b).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  refine (Nat.mul_le_mul_right _ ht).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right h.field.pos (by have := h.ge; omega)

theorem Running.direct_ok (h : r.Running d) (hv : v ∈ r.z.V)
    (hc : a ∈ (r.data d).direct v) :
    2 * (∑ p ∈ ((r.data d).reduced v).filter (fun p => (r.data d).C v p = a),
      (r.data d).reduction v p) < a := by
  rw [h.direct hv] at hc
  rw [h.cut hv]
  apply lt_of_le_of_lt (Nat.mul_le_mul h.good.field.scale (h.good.share d hv hc))
  rw [←pow_succ']
  exact lt_of_le_of_lt (Nat.pow_le_pow_right h.good.field.pos
    (by have := h.good.ge; omega)) (h.good.sw hv hc).2.1

end Rig
end
end Erdos1189.Dense
