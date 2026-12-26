import Erdos1189.KcPin

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

variable {t : Dc.Data} {a : Selector} {r : Core} {h : ℕ} {W : Scope}
  {B T : ℕ → Scope} {p : ℕ → Word} {z : Word}

structure Panel (t : Dc.Data) (a : Selector) (r : Core) (h : ℕ)
    (W : Scope) (B T : ℕ → Scope) (p : ℕ → Word) : Prop where
  ws : t.V.card ≤ W.card
  holes : ∀ i ∈ range t.V.card, (B i).card = t.V.card - 1
  inj : ∀ q ∈ t.M, Set.InjOn (p q) (range t.V.card)
  room : ∀ q ∈ t.M, t.V.card ≤ (T q).card
  live : ∀ z ∈ W, ∀ w : Word, (∀ q ∈ t.M, w q ∈ T q) →
    (∀ q ∈ t.M, ∀ j ∈ range t.V.card, z ∈ B j → w q ≠ p q j) →
    Trace t r (fun y => y a.H = h ∧ y a.q0 = w a.q0) w

theorem Panel.whole (op : Panel t a r h W B T p) (ht : Sound t a) (pay : Budget t r)
    {V : Scope} (vs : V.card = t.V.card)
    (sub : ∀ i ∈ range t.V.card, B i ⊆ V) : W = V := by
  refine eq_of_subset_of_card_le ?_ (vs ▸ op.ws)
  intro x hx
  by_contra miss
  apply ht.no_product (h:=h) pay op.room
  exact fun w mw => op.live x hx w mw fun _ _ i hi bi => False.elim (miss (sub i hi bi))

theorem Panel.fill (op : Panel t a r h W B T p) (ht : Sound t a) (pay : Budget t r) :
    (∀ q ∈ t.M, (T q).card = t.V.card) ∧ ∃ g, Rigid t a r h g := by
  have holes (i : ℕ) (hi : i ∈ range t.V.card) : (B i).card < W.card := by
    have := op.ws
    have := ht.many
    rw [op.holes i hi]
    omega
  have space (q : ℕ) (hq : q ∈ t.M) : (range t.V.card).card ≤ (T q).card := by
    rw [card_range]
    exact op.room _ hq
  obtain ⟨z,hz,g,e,safe⟩ := grids holes op.inj space
  have grid : Grid t a r h g := by
    refine ⟨fun q hq => (e q hq).inj,?_⟩
    exact fun i hi => op.live (z i) (hz _ hi) (fun q => g q i)
      (fun q hq => (e q hq).mem i hi) (safe _ hi)
  have rg := grid.rigid ht pay
  refine ⟨?_,g,rg⟩
  intro q hq
  by_contra ne
  obtain ⟨y,hy,free,out⟩ := (e q hq).spare (lt_of_le_of_ne (space _ hq) (by rw [card_range]; exact Ne.symm ne))
  by_cases base : q = a.q0
  · subst q
    let i := 0
    have hi : i ∈ range t.V.card :=
      mem_range.mpr (lt_of_lt_of_le (by decide : 0 < 3) ht.many)
    let w : Word := fun j => if j = a.q0 then y else g j i
    have mw (j : ℕ) (hj : j ∈ t.M) : w j ∈ T j := by
      by_cases jb : j = a.q0
      · simpa only [w,jb,ite_true] using hy
      simpa only [w,jb,ite_false] using (e j hj).mem i hi
    have aw (j : ℕ) (hj : j ∈ t.M) (k : ℕ) (hk : k ∈ range t.V.card) (bad : z i ∈ B k) :
        w j ≠ p j k := by
      by_cases jb : j = a.q0
      · simpa only [w,jb,ite_true] using (out k hk).symm
      simpa only [w,jb,ite_false] using safe i hi j hj k hk bad
    obtain ⟨j,hj,eq⟩ := rg.base_known ht pay (op.live _ (hz i hi) w mw aw)
    exact free j hj (by simpa only [w,ite_true] using eq)
  obtain ⟨i,hi,locked⟩ := rg.marker ht hq
  let g' : ℕ → Word := fun j k => if j = q ∧ k = i then y else g j k
  have grid' : Grid t a r h g' := by
    constructor
    · intro j hj k hk l hl eq
      unfold g' at eq
      split at eq <;> split at eq
      · exact (‹j = q ∧ k = i›.2).trans (‹j = q ∧ l = i›.2).symm
      · exact False.elim (free l hl (by simpa only [‹j = q ∧ k = i›.1] using eq.symm))
      · exact False.elim (free k hk (by simpa only [‹j = q ∧ l = i›.1] using eq))
      exact (e j hj).inj hk hl eq
    intro k hk
    refine op.live _ (hz k hk) (fun j => g' j k) ?_ ?_
    · intro j hj
      unfold g'
      split
      · rename_i m
        rw [m.1]
        exact hy
      exact (e j hj).mem k hk
    intro j hj l hl bad
    unfold g'
    split
    · rename_i m
      rw [m.1]
      exact (out l hl).symm
    exact safe k hk j hj l hl bad
  have wrong := locked g' (grid'.rigid ht pay)
    (fun j _ => ite_eq_right (fun ij => base ij.1.symm)) (e _ ht.base).inj
  exact free i hi (by simpa only [g',and_self,ite_true] using wrong.symm)

end
end Erdos1189.Dense.Kc
