import Erdos1189.KcOpen

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

open Dc.Data

variable {t : Dc.Data} {a : Selector} {m : Script} {x y : Word} {r : Core}

/-- The old wire rows see only old keys and prime coordinates. -/
theorem wire_preserve {s : Wire} (same : ∀ j, t.Used j → y (t.key j) = x (t.key j))
    (p : Match t.primes y x) (av : Avoids (t.wireRows s) x) : Avoids (t.wireRows s) y := by
  have move {p q : ℕ} {L : Ink} (np : y p = x p) (nq : y q = x q)
      (a : Avoids (paint {p,q} L) x) : Avoids (paint {p,q} L) y := by
    refine avoid_paint.mpr fun w hw m => (avoid_paint.mp a) w hw ?_
    exact match_trans (match_pair.mpr ⟨np.symm,nq.symm⟩) m
  obtain ⟨a,b⟩ := avoid_add.mp av
  refine avoid_add.mpr ⟨avoid_sum.mpr fun v hv => ?_,avoid_sum.mpr fun i hi =>
    avoid_sum.mpr fun q hq => avoid_sum.mpr fun j hj => ?_⟩
  · obtain ⟨own,dir⟩ := avoid_add.mp (avoid_sum.mp a v hv)
    obtain ⟨sm,dig⟩ := avoid_add.mp own
    obtain ⟨feed,trim⟩ := avoid_add.mp dir
    have vg : y (t.G v) = x (t.G v) := same (.gate v) hv
    refine avoid_add.mpr ⟨avoid_add.mpr ⟨avoid_sum.mpr fun i hi => ?_,
      avoid_sum.mpr fun i hi => avoid_sum.mpr fun j hj => ?_⟩,
      avoid_add.mpr ⟨avoid_sum.mpr fun c hc => ?_,avoid_sum.mpr fun q hq => ?_⟩⟩
    · obtain ⟨st,all⟩ := avoid_add.mp (avoid_sum.mp sm i hi)
      have va : y (t.A v i) = x (t.A v i) := same (.small v i) ⟨hv,hi⟩
      refine avoid_add.mpr ⟨move vg va st,avoid_sum.mpr fun q hq => ?_⟩
      obtain ⟨latch,tip⟩ := avoid_add.mp (avoid_sum.mp all q hq)
      have vc : y (t.cp v q) = x (t.cp v q) :=
        same (.localLeaf v q) ⟨hv,mem_biUnion.mpr ⟨i,hi,hq⟩⟩
      exact avoid_add.mpr ⟨move va vc latch,move vc
        (p _ (prime_mem (leaf_mem (band_mem hv (small_mem.mp hi).1) hq))) tip⟩
    · exact move vg (same (.digit i j) ⟨large_band hv hi,mem_range.mp hj⟩)
        (avoid_sum.mp (avoid_sum.mp dig i hi) j hj)
    · exact move vg (same (.direct v c) ⟨hv,hc⟩) (avoid_sum.mp feed c hc)
    exact move (same (.direct v (t.C v q)) ⟨hv,direct_mem hq⟩)
      (p _ (reduced_prime hv hq)) (avoid_sum.mp trim q hq)
  exact move (same (.digit i j) ⟨hi,mem_range.mp hj⟩)
    (p _ (prime_mem (leaf_mem (large_mem.mp hi).1 hq)))
    (avoid_sum.mp (avoid_sum.mp (avoid_sum.mp b i hi) q hq) j hj)

theorem Sound.install (ht : Sound t a) (vx : Valid x) {d : Slot → ℕ} {w : Word}
    (vd : ∀ j, Used t j → d j < a.key j) (vw : ∀ q ∈ t.M, w q < q) :
    ∃ y : Word, Valid y ∧ (∀ j, Used t j → y (a.key j) = d j) ∧ Match t.M y w ∧
      (∀ j, t.Used j → y (t.key j) = x (t.key j)) ∧ Match t.primes y x := by
  let y (p : ℕ) := if f : ∃ j, Used t j ∧ a.key j = p then d f.choose else
                   if p ∈ t.M then w p else x p
  refine ⟨y,?_,?_,?_,?_,?_⟩
  · intro p hp
    unfold y
    split
    · rename_i f
      exact (vd f.choose f.choose_spec.1).trans_eq f.choose_spec.2
    split
    · exact vw _ (by assumption)
    exact vx _ hp
  · intro j hj
    have f : ∃ i, Used t i ∧ a.key i = a.key j := ⟨j,hj,rfl⟩
    exact (dite_eq_left f).trans (congrArg d (ht.key_inj f.choose_spec.1 hj f.choose_spec.2))
  · intro p hp
    unfold y
    split
    · rename_i f
      exact False.elim (ht.key_free _ f.choose_spec.1
        (mem_union_left _ (f.choose_spec.2.symm ▸ hp)))
    rfl
  · intro j hj
    unfold y
    split
    · rename_i f
      exact False.elim (ht.key_apart _ f.choose_spec.1 _ hj f.choose_spec.2)
    exact ite_eq_right (fun k => ht.aux_free _ hj (mem_union_left _ k))
  intro p hp
  unfold y
  split
  · rename_i f
    exact False.elim (ht.key_free _ f.choose_spec.1
      (mem_union_right _ (f.choose_spec.2.symm ▸ hp)))
  exact ite_eq_right (disjoint_right.mp ht.apart hp)

def setting (l z : ℕ) (k : Gate → ℕ) (u : Word) : Slot → ℕ
  | .switch => l
  | .reg => z
  | .main => k none
  | .test q => k (some q)
  | .index i => u i

structure Tuned (t : Dc.Data) (a : Selector) (m : Script) (l : ℕ) (k : Gate → ℕ) : Prop where
  free : l ∈ spare a.L m.unary
  allowed : ∀ j ∈ positions t, k j ∈ m.seat a l j

variable {l z : ℕ} {k : Gate → ℕ} {u w : Word}

theorem Tuned.valid (tu : Tuned t a m l k) (sh : Shared t a m z u w) :
    ∀ j, Used t j → setting l z k u j < a.key j := by
  rintro (_|_|_|q|i) hj
  · exact (spare_mem.mp tu.free).1
  · exact sh.reg
  · exact openAt_lt (tu.allowed none (main_mem t))
  · exact openAt_lt (tu.allowed (some q) (test_mem.mpr hj))
  exact (sh.us i (mem_range.mpr hj)).1

end
end Erdos1189.Dense.Kc
