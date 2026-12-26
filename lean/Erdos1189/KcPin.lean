import Erdos1189.KcRigid
import Erdos1189.KcIndex

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

open Dc.Data

variable {t : Dc.Data} {a : Selector} {r : Core} {h : ℕ} {g g' : ℕ → Word} {q : ℕ}

theorem Rigid.marker (rig : Rigid t a r h g) (ht : Sound t a) (hq : q ∈ t.M) :
    ∃ i ∈ range t.V.card, ∀ g' : ℕ → Word, Rigid t a r h g' →
      (∀ j ∈ range t.V.card, g' a.q0 j = g a.q0 j) →
      Set.InjOn (g a.q0) (range t.V.card) → g' q i = g q i := by
  obtain ⟨v,hv,S,hs,T,m,tq⟩ := ht.seen q hq
  obtain ⟨u,hu,eq⟩ := Multiset.mem_map.mp (Multiset.mem_of_le (rig.terms _ hv _ hs) m)
  have read : q ∈ u.1 ∩ t.M := mem_inter.mpr ⟨eq.symm ▸ tq,hq⟩
  obtain ⟨i,hi,ne,all,tm⟩ := rig.assign v hv
  obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero ne
  refine ⟨i,hi,fun g' r' same inj => ?_⟩
  obtain ⟨j,hj,_,all',tm'⟩ := r'.assign v hv
  have eqij : i = j :=
    inj hi hj ((all y hy).2.symm.trans ((all' y hy).2.trans (same _ hj)))
  subst j
  exact (tm' S hs u hu q read).trans (tm S hs u hu q read).symm

theorem Rigid.base_known (rig : Rigid t a r h g) (ht : Sound t a) (pay : Budget t r)
    {w : Word} (tr : Trace t r (fun y => y a.H = h ∧ y a.q0 = w a.q0) w) :
    ∃ i ∈ range t.V.card, g a.q0 i = w a.q0 := by
  obtain ⟨v,hv,y,hy,_,eq⟩ := tr.has_gate ht pay
  obtain ⟨i,hi,_,all,_⟩ := rig.assign v hv
  exact ⟨i,hi,(all y hy).2.symm.trans eq⟩

/-- On a product of all available letters, even a permutation at one
marker would leave a complete grid. That contradicts the locked row. -/
theorem Sound.no_product (ht : Sound t a) (pay : Budget t r)
    {T : ℕ → Scope} (large : ∀ p ∈ t.M, t.V.card ≤ (T p).card)
    (openAll : ∀ w : Word, (∀ p ∈ t.M, w p ∈ T p) →
      Trace t r (fun y => y a.H = h ∧ y a.q0 = w a.q0) w) : False := by
  obtain ⟨q,hq,nq⟩ := Dc.outside (U:=t.M) (V:={a.q0}) (by
    simp only [card_singleton]; exact lt_of_lt_of_le (by decide : 1 < 2) ht.markers)
  have ne : a.q0 ≠ q := fun eq => nq (mem_singleton.mpr eq.symm)
  choose! g inj mem using fun p hp => extend_labels
    (show (range t.V.card).card ≤ (T p).card by rw [card_range]; exact large p hp)
  have grid : Grid t a r h g :=
    ⟨inj,fun i hi => openAll _ fun p hp => mem p hp i hi⟩
  obtain ⟨i,hi,locked⟩ := (grid.rigid ht pay).marker ht hq
  obtain ⟨j,hj,nj⟩ := Dc.outside (U:=range t.V.card) (V:={i}) (by
    rw [card_singleton,card_range]; exact lt_of_lt_of_le (by decide : 1 < 3) ht.many)
  let sw := Equiv.swap i j
  have on (k : ℕ) (hk : k ∈ range t.V.card) : sw k ∈ range t.V.card := by
    by_cases ki : k = i
    · simpa [sw,ki] using hj
    by_cases kj : k = j
    · simpa [sw,kj] using hi
    rwa [show sw k = k from Equiv.swap_apply_of_ne_of_ne ki kj]
  let g' := fun p => if p = q then (fun k => g p (sw k)) else g p
  have alt : Grid t a r h g' := by
    constructor
    · intro p hp
      unfold g'
      split
      · exact fun _ ha _ hb eq => sw.injective (inj p hp (on _ ha) (on _ hb) eq)
      exact inj _ hp
    intro k hk
    refine openAll (fun p => g' p k) ?_
    intro p hp
    unfold g'
    split
    · exact mem _ hp _ (on k hk)
    exact mem _ hp _ hk
  have eq := locked g' (alt.rigid ht pay)
    (fun k _ => by simp [g',ne]) (inj a.q0 ht.base)
  have changed : g q j = g q i := by simpa [g',sw] using eq
  exact nj (mem_singleton.mpr (inj q hq hj hi changed))

end
end Erdos1189.Dense.Kc
