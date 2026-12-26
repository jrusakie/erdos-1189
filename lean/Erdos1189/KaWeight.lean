import Erdos1189.KaShelf

/-! Charges in the new selector. The largest product is on H, q0, G.
Only G occurs twice, once in the support and once as a quota. -/
namespace Erdos1189.Dense.Ka
open Finset Filter Dc Kc
open scoped Classical
noncomputable section

structure Located (n D : ℕ) (M : Scope) (t : Dc.Data) (a : Kc.Selector) : Prop where
  ge : 100 ≤ D
  size : 2 ≤ n
  types : t.V.card ≤ n
  marks : t.M.card ≤ n
  q0 : a.q0 ∈ t.M
  qm : ∀ q ∈ t.M, q ∈ M ∧ q.Prime ∧ q ≤ n
  ui : ∀ i < t.V.card, a.U i ∈ M ∧ (a.U i).Prime ∧ a.U i ≤ n
  L : Site n 5 a.L
  Z : Site n 5 a.Z
  H : Rig.Bounds n a.H (200*D) (200*D+1)
  test : ∀ q ∈ t.M, Rig.Bounds n (a.Hq q) (200*D) (200*D+1)
  G : ∀ v ∈ t.V, Site n (200*D-5) (t.G v)

namespace Located
variable {n D p q i : ℕ} {M : Scope} {t : Dc.Data} {a : Kc.Selector}

theorem point (h : Located n D M t a) (hp : p ∈ t.M) :
    Point n (shelf n D M) 1 p := by
  obtain ⟨m,pr,l⟩ := h.qm _ hp
  exact point_mark (mem_union_left _ m) pr l

theorem index (h : Located n D M t a) (hi : i < t.V.card) :
    Point n (shelf n D M) 1 (a.U i) := by
  obtain ⟨m,pr,l⟩ := h.ui _ hi
  exact point_mark (mem_union_left _ m) pr l

theorem house (h : Rig.Bounds n p (200*D) (200*D+1)) :
    p ∈ shelf n D M ∧ Point n (shelf n D M) (200*D+1) p := by
  have pm : p ∈ shelf n D M := mem_union_right _ (mem_Ioc.mpr h.2)
  exact ⟨pm,⟨h.1,Or.inr pm⟩,h.2.2⟩

theorem gates (h : Located n D M t a) :
    Pay n (shelf n D M) (600*D-7) (600*D-7) (a.gates t) := by
  obtain ⟨pm,ph⟩ := house (M:=M) h.H
  have qm := mem_union_left (Ioc (n^(200*D)) (n^(200*D+1))) (h.qm _ h.q0).1
  have one (v) (hv : v ∈ t.V) := ph.triple (h.point h.q0) (point_site (h.G v hv)) pm qm
    (e:=200*D-5) ((Nat.sub_le (t.G v) 1).trans (h.G v hv).2.2)
  have := h.ge
  have := h.size
  exact (Pay.many one h.types).up (by omega) (by omega) (by omega)

theorem trials (h : Located n D M t a) :
    Pay n (shelf n D M) (500*D) (500*D) (∑ q ∈ t.M, a.trial t q) := by
  have := h.ge
  have := h.size
  have np : 0 < n := by omega
  have one (q) (hq : q ∈ t.M) :
      Pay n (shelf n D M) (500*D-1) (500*D-1) (a.trial t q) := by
    obtain ⟨pm,ph⟩ := house (M:=M) (h.test q hq)
    have qm : q ∈ shelf n D M := mem_union_left _ (h.qm q hq).1
    have pq := h.point hq
    have pz : Point n (shelf n D M) 5 a.Z := point_site h.Z
    have x := ph.pair pz (c:=5) ((Nat.sub_le a.Z t.V.card).trans h.Z.2.2)
    have y := ph.pair pq (c:=1) ((Nat.sub_le q t.V.card).trans pq.2)
    have z := ph.triple pq pz pm qm (e:=1) (k:=t.V.card) (by simpa using h.types)
    rw [Kc.Selector.trial,show ({a.Hq q,a.Z,q}:Scope) = {a.Hq q,q,a.Z} by
      exact congrArg (insert (a.Hq q)) (pair_comm _ _)]
    let c := 500*D-3
    have first := (x.up (c:=c) (e:=c) np (by unfold c; omega) (by unfold c; omega)).add
      (y.up np (by unfold c; omega) (by unfold c; omega)) h.size
    exact (first.add (z.up np (by unfold c; omega) (by unfold c; omega))
      h.size).up np (by unfold c; omega) (by unfold c; omega)
  exact (Pay.many one h.marks).up np (by omega) (by omega)

end Located

end
end Erdos1189.Dense.Ka
