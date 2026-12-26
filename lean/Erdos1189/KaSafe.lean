import Erdos1189.KaSlots

namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

theorem SetUp.inject (h : r.SetUp) {x y : Place} (hx : r.admitted x) (hy : r.admitted y)
    (e : r.code x = r.code y) : x = y := by
  have P := h.field.pos
  have g : r.z.n^3 ≤ r.z.n^(200*r.z.D-10) :=
    Nat.pow_le_pow_right P (by have := h.ge; omega)
  have f : r.z.n^(200*r.z.D-9) ≤ r.z.n^(200*r.z.D-6) :=
    Nat.pow_le_pow_right P (by omega)
  have t : r.z.n^3 ≤ r.z.n^(200*r.z.D-6) :=
    Nat.pow_le_pow_right P (by have := h.ge; omega)
  cases x <;> cases y <;> simp only [code,admitted] at hx hy e
  · rw [h.high.ginj _ hx _ hy e]
  · have := (h.high.gbounds _ hx).2.1
    have := (h.low.bounds _ hy.1 _ hy.2).2.2
    omega
  · have := (h.high.gbounds _ hx).2.1
    have := (h.high.abounds _ hy.1 _ hy.2.1 _ hy.2.2).2.2
    omega
  · have := (h.high.gbounds _ hy).2.1
    have := (h.low.bounds _ hx.1 _ hx.2).2.2
    omega
  · obtain ⟨rfl,rfl⟩ := h.low.inj _ hx.1 _ hx.2 _ hy.1 _ hy.2 e
    rfl
  · have := (h.low.bounds _ hx.1 _ hx.2).2.2
    have := (h.high.abounds _ hy.1 _ hy.2.1 _ hy.2.2).2.1
    omega
  · have := (h.high.gbounds _ hy).2.1
    have := (h.high.abounds _ hx.1 _ hx.2.1 _ hx.2.2).2.2
    omega
  · have := (h.low.bounds _ hy.1 _ hy.2).2.2
    have := (h.high.abounds _ hx.1 _ hx.2.1 _ hx.2.2).2.1
    omega
  · obtain ⟨rfl,rfl,rfl⟩ := h.high.ainj _ hx.1 _ hx.2.1 _ hx.2.2 _ hy.1 _ hy.2.1 _ hy.2.2 e
    rfl

theorem Running.key_inj (h : r.Running d) :
    Set.InjOn (r.data d).key {k | (r.data d).Used k} := by
  intro i hi j hj e
  obtain ⟨x,hx,a,rfl⟩ := h.origin hi
  obtain ⟨y,hy,b,rfl⟩ := h.origin hj
  rw [h.good.inject hx hy (a.trans (e.trans b.symm))]

theorem SetUp.bused (h : r.SetUp) (hi : i < 600*r.z.D) (hj : j < 600*r.z.D) :
    r.B i j ∈ r.z.L := by
  apply h.indices
  exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image_of_mem _ (mem_range.mpr hj)⟩

theorem SetUp.locate (h : r.SetUp) {x : Place} (hx : r.admitted x) :
    (r.code x).Prime ∧ r.z.n < r.code x ∧
    ((r.code x ∈ r.z.L ∧ r.code x ≤ r.z.n^3) ∨
     (r.z.n^(200*r.z.D-100) < r.code x ∧ r.code x ≤ r.z.n^(200*r.z.D+100))) := by
  have g := h.ge
  have pn := h.field.pos
  cases x with
  | gate v =>
    obtain ⟨pr,l,u⟩ := h.high.gbounds _ hx
    exact ⟨pr,(Nat.le_self_pow (by omega : 200*r.z.D-6 ≠ 0) _).trans_lt l,
      Or.inr ⟨(Nat.pow_le_pow_right pn (by omega)).trans_lt l,
        u.trans (Nat.pow_le_pow_right pn (by omega))⟩⟩
  | address v a i =>
    obtain ⟨pr,l,u⟩ := h.high.abounds _ hx.1 _ hx.2.1 _ hx.2.2
    exact ⟨pr,(Nat.le_self_pow (by omega : 200*r.z.D-10 ≠ 0) _).trans_lt l,
      Or.inr ⟨(Nat.pow_le_pow_right pn (by omega)).trans_lt l,
        u.trans (Nat.pow_le_pow_right pn (by omega))⟩⟩
  | digit i j =>
    obtain ⟨pr,l,u⟩ := h.low.bounds _ hx.1 _ hx.2
    exact ⟨pr,(Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt l,
      Or.inl ⟨h.bused hx.1 hx.2,u⟩⟩

end Rig
end
end Erdos1189.Dense
