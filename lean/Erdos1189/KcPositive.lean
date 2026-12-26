import Erdos1189.KcLive

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

open Dc.Data

variable {t : Dc.Data} {a : Selector}

theorem Sound.coord (ht : Sound t a) (i j : Slot) (hi : Used t i) (hj : Used t j)
    (ne : i ≠ j) : a.key i ≠ a.key j :=
  fun eq => ne (ht.key_inj hi hj eq)

theorem Sound.fresh (ht : Sound t a) (i : Slot) (hi : Used t i)
    {q : ℕ} (hq : q ∈ t.M) : a.key i ≠ q :=
  fun eq => ht.key_free i hi (mem_union_left _ (eq.symm ▸ hq))

theorem Sound.choose_gate (ht : Sound t a) :
    Forces (a.switches t) (fun x => x a.H = 0 ∨ ∃ q ∈ t.M, x (a.Hq q) = 0) := by
  obtain ⟨index,_,all⟩ := pair_surj t.M (range t.M.card) (card_range _).symm
  have unary := unary_below a.L (t.M.card + 1)
    (lt_of_le_of_lt (Nat.zero_le _) ht.switch_size)
  have hub := zero_if (p:=a.L) (q:=a.H)
    (ht.coord .switch .main trivial trivial (by decide)) (ht.gate_pos (main_mem _)) t.M.card
  have other : Forces (∑ q ∈ t.M, block {a.L,a.Hq q} (a.Hq q - 1))
      (fun x => ∀ q ∈ t.M, x a.L = index q → x (a.Hq q) = 0) := by
    refine Forces.sum (C:=fun q x => x a.L = index q → x (a.Hq q) = 0) ?_
    intro q hq
    exact zero_if (ht.coord .switch (.test q) trivial hq (by simp))
      (ht.gate_pos (test_mem.mpr hq)) _
  refine ((unary.both hub).both other).imp ?_
  rintro x _ ⟨⟨low,main⟩,test⟩
  by_cases e : x a.L = t.M.card
  · exact Or.inl (main e)
  obtain ⟨q,hq,eq⟩ := all (x a.L) (mem_range.mpr (by omega))
  exact Or.inr ⟨q,hq,test q hq eq.symm⟩

def sameIndex (t : Dc.Data) (a : Selector) (x : Word) : Prop :=
  x a.Z < t.V.card → ∀ q ∈ t.M, x q < t.V.card → x q = x a.Z

theorem Sound.positive_shared (ht : Sound t a) : Forces (a.registers t) (sameIndex t a) := by
  let goal (i : ℕ) (x : Word) := (x (a.U i) = 0 → x a.Z ∉ (range t.V.card).erase i) ∧
    ∀ q ∈ t.M, x q = i → x (a.U i) = 0
  have per (i : ℕ) (hi : i ∈ range t.V.card) :
      Forces (block {a.Z,a.U i} (t.V.card-1) +
        ∑ q ∈ t.M, block {a.U i,q} (a.U i-1)) (goal i) := by
    have hi' := mem_range.mp hi
    have first : Forces (block {a.Z,a.U i} (t.V.card-1))
        (fun x => x (a.U i) = 0 → x a.Z ∉ (range t.V.card).erase i) := by
      rw [pair_comm]
      exact deny_pair (ht.coord (.index i) .reg hi' trivial (by simp)) 0 _
        (by rw [card_erase_of_mem hi,card_range])
    have rest : Forces (∑ q ∈ t.M, block {a.U i,q} (a.U i-1))
        (fun x => ∀ q ∈ t.M, x q = i → x (a.U i) = 0) := by
      refine Forces.sum (C:=fun q x => x q = i → x (a.U i) = 0) ?_
      intro q hq
      rw [pair_comm]
      exact zero_if (ht.fresh (.index i) hi' hq).symm
        (lt_of_le_of_lt (Nat.zero_le _) (ht.index_size _ hi')) i
    exact first.both rest
  refine (Forces.sum (C:=goal) per).imp ?_
  intro x _ all hz q hq qi
  have both := all (x q) (mem_range.mpr qi)
  by_contra ne
  exact both.1 (both.2 q hq rfl) (mem_erase.mpr ⟨Ne.symm ne,mem_range.mpr hz⟩)

theorem Sound.positive_tests (ht : Sound t a) :
    Forces (∑ q ∈ t.M, a.trial t q) (fun x => sameIndex t a x → ∀ q ∈ t.M, x (a.Hq q) ≠ 0) := by
  let goal := fun q x => sameIndex t a x → x (a.Hq q) ≠ 0
  have per (q : ℕ) (hq : q ∈ t.M) : Forces (a.trial t q) (goal q) := by
    have rz : a.Hq q ≠ a.Z := ht.coord (.test q) .reg hq trivial (by simp)
    have rq : a.Hq q ≠ q := ht.fresh (.test q) hq hq
    have z := below_if rz (lt_of_le_of_lt (Nat.zero_le _) ht.reg_size) 0 t.V.card
    have mark := below_if rq (ht.marker_pos hq) 0 t.V.card
    let y (i j : ℕ) : ℕ := if j = a.Hq q then 0 else i
    have test := cover_points {a.Hq q,a.Z,q} (range t.V.card) y (n:=t.V.card) (by simp)
    refine ((z.both mark).both test).imp ?_
    rintro x _ ⟨⟨reg,low⟩,avoid⟩ same on
    have eq := same (reg on) q hq (low on)
    exact avoid (x a.Z) (mem_range.mpr (reg on)) (match_triple.mpr
      ⟨by simp [y,on],by simp [y,rz.symm],by simp [y,rq.symm,eq]⟩)
  exact (Forces.sum (C:=goal) per).imp fun _ _ all same q hq => all q hq same

theorem Sound.positive_main (ht : Sound t a) :
    Forces (a.main t) (fun x => x a.H = 0 →
      x a.Z < t.V.card ∧ ∀ q ∈ t.M, x q < t.V.card) := by
  have start := below_if (p:=a.H) (q:=a.Z) (ht.coord .main .reg trivial trivial (by decide))
    (lt_of_le_of_lt (Nat.zero_le _) ht.reg_size) 0 t.V.card
  have other : Forces (∑ q ∈ t.M, block {a.H,q} (q-t.V.card))
      (fun x => ∀ q ∈ t.M, x a.H = 0 → x q < t.V.card) :=
    Forces.sum (C:=fun q x => x a.H = 0 → x q < t.V.card) fun q hq =>
      below_if (ht.fresh .main trivial hq) (ht.marker_pos hq) 0 t.V.card
  exact (start.both other).imp fun _ _ hit on => ⟨hit.1 on,fun q hq => hit.2 q hq on⟩

end
end Erdos1189.Dense.Kc
