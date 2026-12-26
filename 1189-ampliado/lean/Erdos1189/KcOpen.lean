import Erdos1189.KcSeat

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

variable {t : Dc.Data} {a : Selector} {m : Script} {q k l z : ℕ} {j : Gate}
    {u w : Word}

theorem Sound.marker_big (ht : Sound t a) (hq : q ∈ t.M) : t.V.card < q :=
  lt_of_le_of_lt (Nat.le_add_right _ _) (ht.marker_room q hq)

theorem Sound.marker_pos (ht : Sound t a) (hq : q ∈ t.M) : 0 < q :=
  lt_of_le_of_lt (Nat.zero_le _) (ht.marker_big hq)

theorem Sound.gate_pos (ht : Sound t a) (hj : j ∈ positions t) : 0 < a.gate j := by
  cases j with
  | none => exact lt_of_le_of_lt (Nat.zero_le _) ht.main_room
  | some q => exact lt_of_le_of_lt (Nat.zero_le _) (ht.test_room q (test_mem.mp hj))

theorem Shared.permit (sh : Shared t a m z u w) (hj : j ∈ positions t)
    (dark : m.Dark t a j k) : m.Permit t a z w j k := by
  cases j with
  | none =>
    constructor
    · have off : k ∉ projected m.zmain a.H := by
        intro bad
        obtain ⟨x,hx,e⟩ := projected_mem.mp bad
        exact dark.free (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hx)))) e
      rw [Script.W,openAt_free off]
      exact mem_range.mpr sh.reg
    intro q hq
    have off : k ∉ projected (m.marker q) a.H := by
      intro bad
      obtain ⟨x,hx,e⟩ := projected_mem.mp bad
      exact dark.free (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_sum.mpr ⟨q,hq,hx⟩))))) e
    rw [Script.letters,openAt_free off]
    exact mem_range.mpr (sh.markers _ hq).1
  | some q =>
    have hq := test_mem.mp hj
    refine ⟨?_,?_,?_⟩
    · have off : k ∉ projected (m.trial q).reg (a.Hq q) := by
        intro bad
        obtain ⟨x,hx,e⟩ := projected_mem.mp bad
        exact dark.free (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hx)))) e
      rw [Script.V,openAt_free off]
      exact mem_range.mpr sh.reg
    · have off : k ∉ projected (m.trial q).marker (a.Hq q) := by
        intro bad
        obtain ⟨x,hx,e⟩ := projected_mem.mp bad
        exact dark.free (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hx)))) e
      rw [Script.R,openAt_free off]
      exact mem_range.mpr (sh.markers _ hq).1
    intro hit
    obtain ⟨x,hx,_⟩ := pair_mem.mp hit
    obtain ⟨mem,eq⟩ := atLetter_mem.mp hx
    exact dark.free (Multiset.mem_add.mpr (Or.inr mem)) eq

theorem Script.Dark.gates (dark : m.Dark t a none k) {v : BandSet} (hv : v ∈ t.V)
    {x : Word} (hx : x ∈ m.core.gates v) : x a.H ≠ k :=
  dark.free (Multiset.mem_add.mpr (Or.inr (Multiset.mem_sum.mpr ⟨v,hv,hx⟩)))

theorem Checks.free_markers (pay : Checks t a m) (ht : Sound t a) (u : Word) :
    ∃ w : Word, ∀ q ∈ t.M, w q < q ∧ ∀ i ∈ range t.V.card, (u i,w q) ∉ m.G a q i := by
  have one (q : ℕ) (hq : q ∈ t.M) :
      ∃ y < q, ∀ i ∈ range t.V.card, (u i,y) ∉ m.G a q i := by
    let B := (range t.V.card).biUnion fun i => projected (m.share i q) q
    have sum : B.card ≤ ∑ i ∈ range t.V.card, a.U i :=
      card_biUnion_le.trans (sum_le_sum fun i hi =>
        (projected_card _ _).trans ((pay.share _ hi _ hq).trans (Nat.sub_le _ _)))
    have lt : B.card < (range q).card := by
      rw [card_range]
      have := ht.marker_room q hq
      omega
    obtain ⟨y,hy,off⟩ := fresh_of_lt lt
    refine ⟨y,mem_range.mp hy,?_⟩
    intro i hi m
    obtain ⟨x,hx,_,e⟩ := pair_mem.mp m
    exact off (mem_biUnion.mpr ⟨i,hi,projected_mem.mpr ⟨x,hx,e⟩⟩)
  choose! w mw av using one
  exact ⟨w,fun q hq => ⟨mw _ hq,av _ hq⟩⟩

theorem Checks.shared (pay : Checks t a m) (ht : Sound t a) :
    ∃ z u w, Shared t a m z u w := by
  have get (i : ℕ) (hi : i ∈ range t.V.card) :
      ∃ y < a.U i, (0,y) ∉ m.F a i := by
    have lt : (projected (m.forbid i) (a.U i)).card < (range (a.U i)).card := by
      rw [card_range]
      have := ht.index_size i (mem_range.mp hi)
      exact lt_of_le_of_lt ((projected_card _ _).trans (pay.forbid i hi)) (by omega)
    obtain ⟨y,hy,off⟩ := fresh_of_lt lt
    refine ⟨y,mem_range.mp hy,fun hit => ?_⟩
    obtain ⟨x,hx,_,eq⟩ := pair_mem.mp hit
    exact off (projected_mem.mpr ⟨x,hx,eq⟩)
  choose! u hu no using get
  obtain ⟨w,hw⟩ := pay.free_markers ht u
  exact ⟨0,u,w,lt_of_le_of_lt (Nat.zero_le _) ht.reg_size,
    fun i hi => ⟨hu _ hi,no _ hi⟩,hw⟩

theorem Checks.complete (pay : Checks t a m) (ht : Sound t a)
    (hz : z < a.Z) (hu : ∀ i ∈ range t.V.card, u i < a.U i ∧ (z,u i) ∉ m.F a i)
    {x : ℕ} (hx : x < q) (miss : ∀ i ∈ range t.V.card, (u i,x) ∉ m.G a q i) :
    ∃ w : Word, Shared t a m z u w ∧ w q = x := by
  obtain ⟨w,hw⟩ := pay.free_markers ht u
  refine ⟨Function.update w q x,⟨hz,hu,?_⟩,Function.update_self ..⟩
  intro p hp
  by_cases e : p = q
  · subst p
    rw [Function.update_self]
    exact ⟨hx,miss⟩
  rw [Function.update_of_ne e]
  exact hw p hp

end
end Erdos1189.Dense.Kc
