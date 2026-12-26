import Erdos1189.KcLive

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

variable {t : Dc.Data} {a : Selector} {m : Script} {l z : ℕ} {k : Gate → ℕ}
    {j : Gate} {u w : Word} {q : ℕ}

theorem Checks.has_heavy (pay : Checks t a m) (ht : Sound t a) (cov : Covers (m.rows t a))
    (hl : l ∈ spare a.L m.unary) : ∃ j ∈ positions t, m.Heavy a l j := by
  by_contra! no
  choose! k hk off using fun j hj => pay.dark ht hj (no j hj)
  have tu : Tuned t a m l k := ⟨hl,hk⟩
  obtain ⟨z,u,w,sh⟩ := pay.shared ht
  have tr := tu.live ht pay cov sh (fun i hi => sh.permit hi (off _ hi))
  obtain ⟨v,hv,x,hx,j,_⟩ := tr.has_gate ht pay.core
  exact (off _ (main_mem t)).gates hv hx j

structure Assigned (t : Dc.Data) (a : Selector) (m : Script) (l : ℕ) (j : Gate) : Prop where
  free : l ∈ spare a.L m.unary
  alone : ∀ i ∈ positions t, i ≠ j → ¬m.Heavy a l i

theorem Checks.allocate (pay : Checks t a m) (ht : Sound t a) (cov : Covers (m.rows t a)) :
    m.unary.card = a.L - (t.M.card + 1) ∧
    ∀ j ∈ positions t, ∃ l, Assigned t a m l j := by
  let A := spare a.L m.unary
  choose! owner mem busy using fun l (hl : l ∈ A) => pay.has_heavy ht cov hl
  have inj : Set.InjOn owner A := by
    intro l hl m hm eq
    have e := busy l hl
    rw [eq] at e
    exact pay.unique (mem m hm) e (busy m hm)
  have sub : A.image owner ⊆ positions t := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    exact mem l hl
  have bound := card_le_card sub
  have e := card_image_of_injOn inj
  have count := count_positions t
  have room : a.L ≤ A.card + m.unary.card := spare_card _ _
  have := pay.unary
  have := ht.switch_size
  have onto : A.image owner = positions t := eq_of_subset_of_card_le sub (by omega)
  have pick (j : Gate) (hj : j ∈ positions t) : ∃ l ∈ A, owner l = j :=
    mem_image.mp (show j ∈ A.image owner by rwa [onto])
  refine ⟨by omega,?_⟩
  intro j hj
  obtain ⟨l,hl,eq⟩ := pick _ hj
  refine ⟨l,hl,?_⟩
  intro i hi ne hot
  obtain ⟨r,hr,rfl⟩ := pick _ hi
  have same := pay.unique hi hot (busy r hr)
  exact ne (same ▸ eq)

theorem Assigned.play (ask : Assigned t a m l j) (ht : Sound t a) (pay : Checks t a m)
    {c : ℕ} (allowed : c ∈ m.seat a l j) :
    ∃ k : Gate → ℕ, Tuned t a m l k ∧ k j = c ∧
      ∀ i ∈ positions t, i ≠ j → m.Dark t a i (k i) := by
  choose! d md off using fun i hi ne => pay.dark ht hi (ask.alone i hi ne)
  refine ⟨Function.update d j c,⟨ask.free,?_⟩,Function.update_self ..,?_⟩
  · intro i hi
    by_cases e : i = j
    · subst i; rw [Function.update_self]; exact allowed
    rw [Function.update_of_ne e]; exact md _ hi e
  intro i hi e
  rw [Function.update_of_ne e]; exact off _ hi e

theorem Assigned.run (ask : Assigned t a m l j) (ht : Sound t a) (pay : Checks t a m)
    (cov : Covers (m.rows t a)) {c : ℕ} (allowed : c ∈ m.seat a l j)
    (sh : Shared t a m z u w) (ok : m.Permit t a z w j c) :
    j = none ∧ Trace t m.core (fun x => x a.H = c ∧ x a.q0 = w a.q0) w := by
  obtain ⟨k,tu,eq,off⟩ := ask.play ht pay allowed
  have tr := tu.live ht pay cov sh (fun i hi => by
    by_cases e : i = j
    · subst i; rw [eq]; exact ok
    exact sh.permit hi (off i hi e))
  have base : j = none := by
    by_contra ne
    obtain ⟨v,hv,x,hx,hit,_⟩ := tr.has_gate ht pay.core
    exact (off _ (main_mem _) (Ne.symm ne)).gates hv hx hit
  rw [base] at eq
  rw [eq] at tr
  exact ⟨base,tr⟩

theorem Checks.selection_full (pay : Checks t a m) (ht : Sound t a) (hj : j ∈ positions t)
    {L : Ink} (quota : L.card ≤ a.Z - t.V.card)
    (all : ∀ c ∈ m.seat a l j, (openAt L (a.gate j) a.Z c).card = t.V.card) :
    (m.link j).card = a.gate j - 1 ∧ L.card = a.Z - t.V.card := by
  have ub := full_at_unique (q:=a.gate j) (Nat.sub_pos_of_lt ht.reg_size) quota
    (fun c hc => (openAt_eq quota ht.reg_size.le (all c hc)).2)
  obtain ⟨c,hc⟩ := pay.open_seat ht hj l
  have bound := pay.link hj
  have top : a.gate j ≤ (m.seat a l j).card + (m.link j).card := openAt_min _ _ _ _
  exact ⟨by omega,(openAt_eq quota ht.reg_size.le (all c hc)).1⟩

end
end Erdos1189.Dense.Kc
