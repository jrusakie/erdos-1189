import Erdos1189.KaWeight

namespace Erdos1189.Dense.Ka
open Finset Filter Dc Kc
open scoped Classical
noncomputable section

namespace Located
variable {n D p q i : ℕ} {M : Scope} {t : Dc.Data} {a : Kc.Selector}

theorem switches (h : Located n D M t a) :
    Pay n (shelf n D M) (500*D) (500*D) (a.switches t) := by
  have := h.ge
  have := h.size
  have np : 0 < n := by omega
  have L : Point n (shelf n D M) 5 a.L := point_site h.L
  have x : Pay n (shelf n D M) 5 (5+5) (block {a.L} (a.L-(t.M.card+1))) := by
    have e := (Nat.sub_le a.L (t.M.card+1)).trans L.2
    refine Pay.line ⟨⟨by simp,?_⟩,Or.inl (by simp)⟩ e ?_
    · simpa using L.1
    · rw [pow_add]
      exact Nat.mul_le_mul (by simpa [volume] using L.2) e
  have y := L.pair (house h.H).2 (c:=200*D+1) ((Nat.sub_le a.H 1).trans h.H.2.2)
  have ys (q) (hq : q ∈ t.M) := L.pair (house (h.test q hq)).2 (c:=200*D+1)
    ((Nat.sub_le (a.Hq q) 1).trans (h.test q hq).2.2)
  let c := 500*D-2
  have first := (x.up (c:=c) (e:=c) np (by unfold c; omega) (by unfold c; omega)).add
    (y.up np (by unfold c; omega) (by unfold c; omega)) h.size
  exact (first.add ((Pay.many ys h.marks).up np (by unfold c; omega) (by unfold c; omega))
    h.size).up np (by unfold c; omega) (by unfold c; omega)

theorem registers (h : Located n D M t a) :
    Pay n (shelf n D M) (500*D) (500*D) (a.registers t) := by
  have := h.ge
  have := h.size
  have np : 0 < n := by omega
  have one (i) (hi : i ∈ range t.V.card) :
      Pay n (shelf n D M) 3 8 (block {a.Z,a.U i} (t.V.card - 1) +
        ∑ q ∈ t.M, block {a.U i,q} (a.U i - 1)) := by
    have u := h.index (mem_range.mp hi)
    have z : Point n (shelf n D M) 5 a.Z := point_site h.Z
    have x := z.pair u (c:=1) (k:=t.V.card - 1) (by simpa using (Nat.sub_le _ 1).trans h.types)
    have ys (q) (hq : q ∈ t.M) := u.pair (h.point hq) (c:=1) ((Nat.sub_le _ 1).trans u.2)
    exact (x.up (c:=2) (e:=7) np (by decide) (by decide)).add
      ((Pay.many ys h.marks).up np (by decide) (by decide)) h.size
  exact (Pay.many one (by simpa using h.types)).up np (by omega) (by omega)

theorem main (h : Located n D M t a) :
    Pay n (shelf n D M) (500*D) (500*D) (a.main t) := by
  have := h.ge
  have := h.size
  have np : 0 < n := by omega
  have u := (house (M:=M) h.H).2
  have x := u.pair (point_site h.Z) (c:=5) ((Nat.sub_le a.Z t.V.card).trans h.Z.2.2)
  have ys (q) (hq : q ∈ t.M) := u.pair (h.point hq) (c:=1)
    ((Nat.sub_le q t.V.card).trans (h.point hq).2)
  let c := 500*D-1
  have b := (x.up (c:=c) (e:=c) np (by unfold c; omega) (by unfold c; omega)).add
    ((Pay.many ys h.marks).up np (by unfold c; omega) (by unfold c; omega)) h.size
  exact b.up np (by unfold c; omega) (by unfold c; omega)

theorem bill (h : Located n D M t a) :
    Pay n (shelf n D M) (600*D-6) (600*D-6) (a.stock t) := by
  have := h.ge
  have := h.size
  have np : 0 < n := by omega
  have x := h.switches.add h.registers h.size
  have y := x.add (h.trials.up np (by omega) (by omega)) h.size
  have z := y.add (h.main.up np (by omega) (by omega)) h.size
  exact ((z.up (c:=600*D-7) (e:=600*D-7) np (by omega) (by omega)).add
    h.gates h.size).up np (by omega) (by omega)

end Located

end
end Erdos1189.Dense.Ka
