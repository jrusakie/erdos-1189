import Erdos1189.KaPlaced

namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {s : Selector} {d : Choice} {q i : ℕ}

theorem Placed.injection (h : r.Placed s) (d : Choice) :
    Set.InjOn s.key {k | Kc.Used (r.activeData d) k} := by
  have n0 := h.good.field.pos
  have ge := h.good.ge
  obtain ⟨_,z,z'⟩ := h.Z
  obtain ⟨_,l,l'⟩ := h.L
  have b := h.H.2.1
  have sep := h.sep
  have ln : r.z.n ≤ r.z.n^4 := Nat.le_self_pow (by decide) _
  have un : r.z.n^5 ≤ r.z.n^(200*r.z.D) := Nat.pow_le_pow_right n0 (by omega)
  have ul : r.z.n^4 ≤ r.z.n^5 := Nat.pow_le_pow_right n0 (by decide)
  have test (p) (hp : p ∈ r.z.Q) : r.z.n^(200*r.z.D) < s.Hq p := (h.Hq hp).2.1
  have ind (j) (hj : j < (r.activeData d).V.card) : s.U j ≤ r.z.n := (h.u hj).2
  have dist (p) (hp : p ∈ r.z.Q) : s.H ≠ s.Hq p := by
    rw [h.main]
    exact fun e => (h.good.Qprime hp).1.pos.ne (h.hinj _ (Nat.zero_le _) _ (h.good.Qprime hp).2 e)
  intro x hx y hy e
  change Kc.Used _ x at hx
  change Kc.Used _ y at hy
  cases x <;> cases y <;> simp only [Selector.key,Kc.Used,active_marks] at hx hy e
  all_goals try rfl
  all_goals try exact absurd e sep
  all_goals try exact absurd e.symm sep
  all_goals try exact absurd e (dist _ hy)
  all_goals try exact absurd e.symm (dist _ hx)
  all_goals try exact congrArg Slot.test (h.hinj _ (h.good.Qprime hx).2 _ (h.good.Qprime hy).2 e)
  all_goals try exact congrArg Slot.index (h.uinj _ hx _ hy e)
  all_goals try have h₁ := test _ hx
  all_goals try have h₂ := test _ hy
  all_goals try have h₃ := ind _ hx
  all_goals try have h₄ := ind _ hy
  all_goals omega

theorem Placed.locate (h : r.Placed s) (k) (u : Kc.Used (r.activeData d) k) :
    (s.key k ∈ r.z.M ∧ s.key k ∈ r.z.L) ∨
    (r.z.n^4 < s.key k ∧ s.key k ≤ r.z.n^5 ∧ s.key k ∈ r.z.L) ∨
    (r.z.n^(200*r.z.D) < s.key k ∧ s.key k ≤ r.z.n^(200*r.z.D+1)) := by
  cases k with
  | switch => exact Or.inr (Or.inl ⟨h.L.2.1,h.L.2.2,h.outL⟩)
  | reg => exact Or.inr (Or.inl ⟨h.Z.2.1,h.Z.2.2,h.outZ⟩)
  | main => exact Or.inr (Or.inr h.H.2)
  | test q =>
    change q ∈ (r.activeData d).M at u
    rw [active_marks] at u
    exact Or.inr (Or.inr (h.Hq u).2)
  | index i => exact Or.inl ⟨(h.index _ u).1,(h.index _ u).2.1⟩

end Rig
end
end Erdos1189.Dense

