import Erdos1189.DaCostDirect
import Erdos1189.DcChain

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

theorem Ready.mark (hi : i < r.z.l) (hp : p ∈ r.z.f i) : p ∈ r.z.M :=
  mem_biUnion.mpr ⟨i,mem_range.mpr hi,hp⟩

theorem Ready.mnon (h : r.Ready) : r.z.M.Nonempty := by
  have hc := h.valid.cycles.1 0 h.valid.used
  obtain ⟨p,hp⟩ := card_pos.mp ((by decide : 0 < 3).trans_le hc)
  exact ⟨p,mark (r:=r) h.valid.used hp⟩

theorem Ready.only (h : r.Ready) (x : S.Nonempty) (sm : S ⊆ r.z.M)
    (l : a ≤ r.z.n) : Pay r.z.n r.z.M 1 2 (block S a) := by
  have good : Upper r.z.n r.z.M r.z.M :=
    ⟨h.mnon,fun p hp => ⟨(h.valid.fixed _ hp).1,Or.inr hp⟩⟩
  have pos := upper_volume good
  have le : volume S ≤ volume r.z.M :=
    Nat.le_of_dvd pos (prod_dvd_prod_of_subset _ _ _ sm)
  refine Pay.line ⟨⟨x,fun p hp => good.2 p (sm hp)⟩,Or.inr ?_⟩ (by simpa) ?_
  · rw [sdiff_eq_empty_iff_subset.mpr sm]; simp
  · simpa [sq] using Nat.mul_le_mul (le.trans h.cyc.2) l

theorem Ready.cycle (h : r.Ready) (hi : i ∈ range r.z.l) :
    Pay r.z.n r.z.M 3 4 (cycleStock (r.z.f i)) := by
  have e := mem_range.mp hi
  have sz : (r.z.f i).card ≤ r.z.n := by
    have sub : r.z.f i ⊆ Icc 1 r.z.n := fun p hp => by
      have t := h.valid.fixed _ (mark (r:=r) e hp)
      exact mem_Icc.mpr ⟨t.1.pos,t.2⟩
    simpa using card_le_card sub
  have one (p) (hp : p ∈ r.z.f i) : Pay r.z.n r.z.M 1 2 (block {p} (p-2)) :=
    h.only (by simp) (singleton_subset_iff.mpr (mark (r:=r) e hp))
      ((Nat.sub_le ..).trans (h.valid.fixed _ (mark (r:=r) e hp)).2)
  have both (j) (_ : j ∈ range (r.z.f i).card) : Pay r.z.n r.z.M 1 2
      (block {bead (r.z.f i) j,bead (r.z.f i) (j+1)} 1) := by
    have pos := (by decide : 0 < 3).trans_le (h.valid.cycles.1 i e)
    exact h.only (by simp) (insert_subset (mark (r:=r) e (bead_mem pos j))
      (singleton_subset_iff.mpr (mark (r:=r) e (bead_mem pos _)))) h.field.pos
  exact (Pay.many one sz).add (Pay.many both (by simpa)) h.field.scale

theorem Ready.pay_circuits (h : r.Ready) (d : Choice) :
    Pay r.z.n r.z.M 4 5 ((r.data d).circuits) := by
  have le : (range r.z.l).card ≤ r.z.n := by
    rw [card_range]
    exact Nat.lt_two_pow_self.le.trans h.cyc.1
  exact Pay.many (fun _ hi => h.cycle hi) le

theorem Ready.pay_marker (h : r.Ready) (d : Choice) :
    Pay r.z.n r.z.M 1 2 ((r.data d).markerOnly) :=
  h.only h.mnon Subset.rfl ((Nat.sub_le ..).trans h.cyc.1)

theorem Ready.pay_gates (h : r.Ready) (d : Choice) :
    Pay r.z.n r.z.M (200*r.z.D+2) (400*r.z.D+4) ((r.data d).gates) := by
  have one (v) (hv : v ∈ r.z.V) :
      Pay r.z.n r.z.M (200*r.z.D+1) (400*r.z.D+3)
        (block (insert (r.G v) r.z.M) (r.G v-1)) := by
    obtain ⟨pr,l,u⟩ := h.gate hv
    have out : r.G v ∉ r.z.M := fun hm => l.not_ge (h.valid.fixed _ hm).2
    have le := (Nat.sub_le (r.G v) 1).trans u
    refine Pay.line ⟨⟨by simp,?_⟩,Or.inr ?_⟩ le ?_
    · intro p hp
      rcases mem_insert.mp hp with rfl|e
      · exact ⟨pr,Or.inl l⟩
      exact ⟨(h.valid.fixed _ e).1,Or.inr e⟩
    · have sub : insert (r.G v) r.z.M \ r.z.M ⊆ {r.G v} := by
        intro x hx
        obtain ⟨a,b⟩ := mem_sdiff.mp hx
        exact mem_singleton.mpr ((mem_insert.mp a).resolve_right b)
      simpa using card_le_card sub
    · rw [volume,prod_insert out]
      refine (Nat.mul_le_mul (Nat.mul_le_mul u h.cyc.2) le).trans ?_
      rw [←pow_succ,←pow_add]
      exact Nat.pow_le_pow_right h.field.pos (by omega)
  exact Pay.many (I:=r.z.V) one (by have := h.largeN; omega)

end Rig

end
end Erdos1189.Dense
