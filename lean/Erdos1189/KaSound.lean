import Erdos1189.KaRooms

namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {s : Selector} {d : Choice}

theorem Running.sound (h : r.Running d) (a : r.Placed s) : Kc.Sound (r.activeData d) s := by
  have b := h.good
  have e := b.field
  refine ⟨e.good,a.many,?_,?_,?_,a.injection d,a.free,a.apart h,?_,a.reg,
    fun _ hi => (a.index _ hi).2.2,?_,?_,?_,
    fun _ hp => (b.prime_bounds (d:=d) hp).1.two_le,?_,h.key_inj,h.free,?_,e.haveLeaf,
    fun _ hv _ hw _ hs _ ht ht' => e.anti hv hw hs ht ht',
    fun _ hv _ hi _ hp => e.extend hv hi hp,fun _ _ _ a => e.assembly a,
    fun _ hv _ hs => h.fit.count hv hs,?_,
    fun _ hv _ hp => h.fit.used hv hp,fun _ hv _ hw r => b.valid.ordered hv hw r,?_,
    fun _ hv _ hi _ hp => (h.fit.offer.amounts _ hv _ hi _ hp).1,?_,
    fun _ hv _ hi => h.sm_ok hv hi,fun _ hi => b.lg_ok hi,?_,
    fun _ hv _ hc => h.direct_ok hv hc,?_⟩
  · rw [active_marks]
    exact b.valid.two_marks (card_pos.mp (by have := a.many; omega))
  · rw [active_marks]; exact a.base
  · rw [active_marks]; exact fun _ hp => h.fit.seen hp
  · rw [active_marks]; exact a.switch
  · rw [active_marks]; exact a.room
  · rw [active_marks]; exact a.budget
  · rw [active_marks]; exact fun _ hq => a.test hq
  · rw [active_marks]
    exact disjoint_left.mpr fun p hp hx => (b.prime_bounds (d:=d) hx).2.not_ge (b.Qprime hp).2
  · exact fun _ _ _ _ ne => disjoint_left.mpr fun _ hp hq => ne (e.index hp hq)
  · rw [active_marks]
    intro v hv S hs T ht
    obtain ⟨i,j,k⟩ := h.fit.read hv hs ht
    exact ⟨i,j,card_pos.mp ((by decide : 0 < 2).trans_le k)⟩
  · intro v hv
    apply disjoint_left.mpr
    intro p hp hx
    obtain ⟨i,hi,f⟩ := mem_biUnion.mp hx
    obtain ⟨a,c⟩ := mem_filter.mp hi
    exact b.valid.bigout hv hp a c f
  · intro v hv
    change 2 * (_ + ((r.data d).direct v).card) < _
    rw [h.direct hv]
    exact b.slots hv
  · exact fun _ hv _ hi _ hp => (h.at_large hv (mem_biUnion.mpr ⟨_,hi,hp⟩)).le
  · apply load_bound (t:=r.activeData d) e b.avg b.rows
    exact fun _ hv _ hs _ hp => (Nat.mul_le_mul_left _ (h.fit.offer.fit hv hs)).trans
      (e.room_lt hv hs hp).le

end Rig
end
end Erdos1189.Dense
