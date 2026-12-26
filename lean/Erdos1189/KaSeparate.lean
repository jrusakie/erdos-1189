import Erdos1189.KaKeys

namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {s : Selector} {d : Choice}

theorem Placed.free (h : r.Placed s) (k) (u : Kc.Used (r.activeData d) k) :
    s.key k ∉ (r.activeData d).M ∪ (r.activeData d).primes := by
  intro hx
  have n0 := h.good.field.pos
  have ge := h.good.ge
  have ln : r.z.n ≤ r.z.n^4 := Nat.le_self_pow (by decide) _
  have un : r.z.n^4 ≤ r.z.n^(200*r.z.D) := Nat.pow_le_pow_right n0 (by omega)
  rcases mem_union.mp hx with hm|hp
  · rw [active_marks] at hm
    have low := (h.good.Qprime hm).2
    rcases h.locate _ u with e|e|e
    · exact h.good.valid.Qfree hm e.2
    · omega
    · omega
  change s.key k ∈ (r.data d).primes at hp
  have lt := (h.good.prime_bounds hp).2
  rcases h.locate _ u with e|e|e
  · exact lt.not_ge (h.good.valid.fixed _ e.1).2
  · rcases mem_union.mp hp with hf|he
    · obtain ⟨i,hi,fi⟩ := mem_biUnion.mp hf
      have lo := (h.good.field.leaf_bounds hi fi).1
      exact lo.not_ge (e.2.1.trans (Nat.pow_le_pow_right n0 (by decide)))
    · obtain ⟨v,hv,m⟩ := mem_biUnion.mp he
      exact (h.good.valid.extra hv m).2.2.2.2 e.2.2
  · rcases mem_union.mp hp with hf|he
    · obtain ⟨i,hi,fi⟩ := mem_biUnion.mp hf
      obtain ⟨_,_,a,b⟩ := h.good.field.leaf_bounds hi fi
      rcases le_or_gt i (200*r.z.D) with x|x
      · exact e.1.not_ge ((a x).trans (Nat.pow_le_pow_right n0 (by omega)))
      · exact (b x).not_ge (e.2.trans (Nat.pow_le_pow_right n0 (by omega)))
    · obtain ⟨v,hv,m⟩ := mem_biUnion.mp he
      exact e.1.not_ge ((h.good.valid.extra hv m).2.2.1.trans (Nat.pow_le_pow_right n0 (by omega)))

theorem SetUp.below (h : r.SetUp) {x : Place} (hx : r.admitted x) :
    r.code x ≤ r.z.n^(200*r.z.D) := by
  have ge := h.ge
  have n0 := h.field.pos
  cases x with
  | gate v => exact (h.high.gbounds _ hx).2.2.trans (Nat.pow_le_pow_right n0 (by omega))
  | digit i j =>
    exact (h.low.bounds _ hx.1 _ hx.2).2.2.trans (Nat.pow_le_pow_right n0 (by omega))
  | address v w i =>
    exact (h.high.abounds _ hx.1 _ hx.2.1 _ hx.2.2).2.2.trans
      (Nat.pow_le_pow_right n0 (by omega))

theorem Placed.apart (h : r.Placed s) (e : r.Running d)
    (k) (u : Kc.Used (r.activeData d) k) (j) (y : (r.activeData d).Used j) :
    s.key k ≠ (r.activeData d).key j := by
  obtain ⟨x,hx,z,_⟩ := e.origin (k:=j) y
  change s.key k ≠ (r.data d).key j
  rw [←z]
  obtain ⟨_,p,l⟩ := h.good.locate hx
  have ge := h.good.ge
  have n0 := h.good.field.pos
  rcases h.locate _ u with m|m|m
  · exact ne_of_lt ((h.good.valid.fixed _ m.1).2.trans_lt p)
  · rcases l with b|b
    · exact ne_of_gt ((b.2.trans (Nat.pow_le_pow_right n0 (by decide : 3 ≤ 4))).trans_lt m.1)
    · exact ne_of_lt ((m.2.1.trans (Nat.pow_le_pow_right n0 (by omega))).trans_lt b.1)
  · exact ne_of_gt ((h.good.below hx).trans_lt m.1)

end Rig
end
end Erdos1189.Dense
