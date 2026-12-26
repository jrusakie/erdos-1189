import Erdos1189.KcTrace

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

open Dc.Data

structure Book where
  rows : Loaded
  pure : Ink
  name : ℕ → Word

structure LegalBook (d : Dc.Data) (b : Book) : Prop where
  circuits : FitsIn d.circuits b.rows
  cost : b.pure.card ≤ 2^d.l - d.V.card
  some : d.M.Nonempty
  separate : ∀ i ∈ range d.V.card, ∀ j ∈ range d.V.card, Match d.M (b.name i) (b.name j) → i = j
  read : ∀ x, Valid x → Avoids b.rows x → EmptyAt d.M b.pure x →
    ∃ i ∈ range d.V.card, Match d.M x (b.name i)

variable {d : Dc.Data} {b : Book} {t : Dc.Data} {a : Selector}

theorem signs_separate (h : d.Sound) {u v : Word} (hu : u ∈ d.bits) (hv : v ∈ d.bits)
    (eq : Match d.M (d.sign u) (d.sign v)) : u = v := by
  refine box_ext hu hv ?_
  intro i hi
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3)
    (h.cycles.1 i (mem_range.mp hi)))
  have a : d.cycleIndex p = i := h.glue_eq (mem_range.mp hi) hp (fun j _ => j)
  simpa only [sign,a] using eq p (cycle_sub (mem_range.mp hi) hp)

theorem Sound.book (h : Sound t a) : ∃ b, LegalBook (copyData t) b := by
  let d := copyData t
  have ok : d.Sound := h.copy
  have hm : d.M.Nonempty := by
    have pos : 0 < d.l := lt_of_lt_of_le (by decide : 0 < 3) h.many
    obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (ok.cycles.1 0 pos))
    exact ⟨p,cycle_sub pos hp⟩
  have bc : d.bits.card = 2^d.l := by simp [bits]
  obtain ⟨B,sub,sz⟩ := exists_subset_card_eq (show d.V.card ≤ d.bits.card by rw [bc]; exact ok.ample)
  obtain ⟨u,mem,all⟩ := pair_surj (range d.V.card) B (by rw [card_range,sz])
  have inj : Set.InjOn u (range d.V.card) := by
    apply card_image_iff.mp
    have eq : (range d.V.card).image u = B := by
      ext z
      exact mem_image.trans ⟨fun ⟨i,hi,e⟩ => e ▸ mem i hi,all z⟩
    rw [eq,card_range,sz]
  obtain ⟨C,pay,bin⟩ := ok.binary
  let L : Ink := (d.bits \ B).val.map d.sign
  refine ⟨⟨C,L,fun i => d.sign (u i)⟩,pay,?_,hm,?_,?_⟩
  · simp only [L,Multiset.card_map,card_val,card_sdiff_of_subset sub,bc,sz]
    exact le_rfl
  · intro i hi j hj eq
    exact inj hi hj (signs_separate ok (sub (mem _ hi)) (sub (mem _ hj)) eq)
  intro x vx av pure
  obtain ⟨z,hz,m⟩ := bin x vx av
  have zb : z ∈ B := by
    by_contra bad
    exact pure (d.sign z) (Multiset.mem_map.mpr ⟨z,mem_sdiff.mpr ⟨hz,bad⟩,rfl⟩) m
  obtain ⟨i,hi,rfl⟩ := all _ zb
  exact ⟨i,hi,m⟩

def stamp (d : Dc.Data) (b : Book) (P : ℕ → Prop) (y : Word) : Word :=
  overlay d.M (if h : ∃ i ∈ range d.V.card, P i then b.name h.choose else id) y

theorem stamp_off {p : ℕ} (m : p ∉ d.M) (b : Book) (P : ℕ → Prop) (y : Word) :
    stamp d b P y p = y p := by simp [stamp,overlay,m]

theorem LegalBook.encode (_ok : LegalBook d b) {i : ℕ} {P : ℕ → Prop} {x : Word}
    (hi : i ∈ range d.V.card) (m : Match d.M x (b.name i))
    (p : P i) (un : ∀ j ∈ range d.V.card, P j → j = i) (y : Word) :
    Match d.M x (stamp d b P y) := by
  have e : ∃ j ∈ range d.V.card, P j := ⟨i,hi,p⟩
  intro q hq
  simpa only [stamp,overlay,hq,ite_true,dite_eq_left e,un _ e.choose_spec.1 e.choose_spec.2]
    using m q hq

theorem LegalBook.decode (ok : LegalBook d b) {i : ℕ} {P : ℕ → Prop} {x y : Word}
    (hi : i ∈ range d.V.card) (m : Match d.M x (b.name i))
    (vx : ∀ p ∈ d.M, x p < p) (e : Match d.M x (stamp d b P y)) : P i := by
  by_cases a : ∃ j ∈ range d.V.card, P j
  · have eq : Match d.M x (b.name a.choose) := by
      intro q hq
      simpa only [stamp,overlay,hq,ite_true,dite_eq_left a] using e q hq
    have same := ok.separate _ hi _ a.choose_spec.1 (match_trans (match_symm m) eq)
    exact same.symm ▸ a.choose_spec.2
  obtain ⟨p,hp⟩ := ok.some
  have bad : x p = p := by
    simpa only [stamp,overlay,hp,ite_true,dite_eq_right a,id_eq] using e p hp
  exact False.elim ((vx p hp).ne bad)

end
end Erdos1189.Dense.Kc
