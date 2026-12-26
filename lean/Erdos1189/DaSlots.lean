import Erdos1189.DaRig

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

abbrev Bounds (n x lo hi : ℕ) := x.Prime ∧ n^lo < x ∧ x ≤ n^hi

theorem Ready.div (h : r.Ready) (hv : v ∈ r.z.V) (hp : p ∈ r.allLarge v) :
    p/r.z.n^(100*r.z.D) ≤ r.z.n^(200*r.z.D-100) := by
  apply Nat.div_le_of_le_mul
  rw [←pow_add,show 100*r.z.D+(200*r.z.D-100) = 300*r.z.D-100 by have := h.ge; omega]
  exact (h.leaf_big hv hp).2.1

theorem Ready.limits (h : r.Ready) (hv : v ∈ r.z.V) (hp : p ∈ r.altered v) :
    2 ≤ (r.param v p).1 ∧ (r.param v p).1 < 4 ∧
    (r.param v p).2 ≤ r.z.n^(200*r.z.D-100) := by
  by_cases e : p ∈ r.z.extras v
  · simpa [param,e] using (h.valid.extra hv e).2.2.1
  simpa [param,e] using h.div hv ((mem_union.mp hp).resolve_left e)

theorem Ready.eq (h : r.Ready)
    (hv : v ∈ r.z.V) (hw : w ∈ r.z.V) (hp : p ∈ r.altered v) (hq : q ∈ r.altered w)
    (e : r.settings v p = r.settings w q) :
    v = w ∧ r.param v p = r.param w q := by
  obtain ⟨_,x,y⟩ := h.limits hv hp
  obtain ⟨_,x',y'⟩ := h.limits hw hq
  obtain ⟨v',eq,r'⟩ := h.high.ainj _ hv _ x _ y _ hw _ x' _ y' e
  exact ⟨v',Prod.ext eq r'⟩

theorem Ready.sw (h : r.Ready) (hv : v ∈ r.z.V) (hp : p ∈ r.switches v) :
    Bounds r.z.n p (200*r.z.D-10) (200*r.z.D-9) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨_,u,x⟩ := h.limits hv ha
  exact h.high.abounds _ hv _ u _ x

theorem Ready.sw_count (h : r.Ready) (hv : v ∈ r.z.V) :
    (r.switches v).card ≤ r.z.n^(200*r.z.D-9) := by
  have sub : r.switches v ⊆ Icc 1 (r.z.n^(200*r.z.D-9)) := by
    intro p hp
    have e := h.sw hv hp
    exact mem_Icc.mpr ⟨e.1.pos,e.2.2⟩
  simpa using card_le_card sub

theorem Ready.ab (h : r.Ready) (hv : v ∈ r.z.V) (hi : i ∈ v) :
    Bounds r.z.n (r.A v 0 i) (200*r.z.D-10) (200*r.z.D-9) := by
  have e := h.small_index (in_bands hv hi)
  have := h.largeN
  have := h.ge
  exact h.high.abounds _ hv _ (by decide) _ ((show i ≤ r.z.n by omega).trans
    (Nat.le_self_pow (by omega) _))

theorem Ready.local_address (h : r.Ready) (hv : v ∈ r.z.V)
    (hp : p ∈ (r.small v).biUnion r.z.F) :
    Bounds r.z.n (r.A v 1 p) (200*r.z.D-10) (200*r.z.D-9) :=
  h.high.abounds _ hv _ (by decide) _ (h.local_small hv hp)

theorem Ready.digit (h : r.Ready) (hi : i ∈ r.bands) (hj : j < 600*r.z.D) :
    Bounds r.z.n (r.B i j) 2 3 :=
  h.low.bounds _ (h.small_index hi) _ hj

inductive Place where
  | gate (v : Scope)
  | digit (i j : ℕ)
  | address (v : Scope) (a i : ℕ)

def admitted (r : Rig) : Place → Prop
  | .gate v => v ∈ r.z.V
  | .digit i j => i < 600*r.z.D ∧ j < 600*r.z.D
  | .address v a i => v ∈ r.z.V ∧ a < 4 ∧ i ≤ r.z.n^(200*r.z.D-100)

def code (r : Rig) : Place → ℕ
  | .gate v => r.G v
  | .digit i j => r.B i j
  | .address v a i => r.A v a i

def keyOf (r : Rig) : Place → Key
  | .gate v => .gate v
  | .digit i j => .digit i j
  | .address v 0 i => .small v i
  | .address v 1 i => .localLeaf v i
  | .address v (a+2) i => .direct v (r.A v (a+2) i)

theorem Active.origin (h : r.Active d) {k : Key} (u : (r.data d).Used k) :
    ∃ a : Place, r.admitted a ∧ r.code a = (r.data d).key k ∧ r.keyOf a = k := by
  cases k with
  | gate v => exact ⟨.gate v,u,rfl,rfl⟩
  | digit i j =>
    have e : i ∈ r.bands := (mem_filter.mp u.1).1
    exact ⟨.digit i j,⟨h.good.small_index e,u.2⟩,rfl,rfl⟩
  | small v i =>
    have e : i ∈ v := (mem_filter.mp u.2).1
    have hh := h.good.small_index (in_bands u.1 e)
    have := h.good.largeN
    have := h.good.ge
    exact ⟨.address v 0 i,⟨u.1,by decide,(show i ≤ r.z.n by omega).trans
      (Nat.le_self_pow (by omega) _)⟩,rfl,rfl⟩
  | localLeaf v p =>
    exact ⟨.address v 1 p,⟨u.1,by decide,h.good.local_small u.1 u.2⟩,rfl,rfl⟩
  | direct v c =>
    obtain ⟨hv,hm⟩ := u
    rw [h.direct hv] at hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨lo,lt,le⟩ := h.good.limits hv hp
    refine ⟨.address v (r.param v p).1 (r.param v p).2,⟨hv,lt,le⟩,rfl,?_⟩
    change _ = Key.direct v (r.A v (r.param v p).1 (r.param v p).2)
    generalize (r.param v p).1 = a at lo ⊢
    match a with
    | 0 | 1 => omega
    | _+2 => rfl

end Rig

end
end Erdos1189.Dense
