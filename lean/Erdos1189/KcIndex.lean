import Erdos1189.KcData

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

variable {I W T : Scope} {p : Word}

theorem extend_labels (h : I.card ≤ T.card) :
    ∃ f : Word, Set.InjOn f I ∧ ∀ i ∈ I, f i ∈ T := by
  let e (i : ↥I) := (enumerate T).symm (Fin.castLE h (enumerate I i))
  let f (i : ℕ) := if hi : i ∈ I then (e ⟨i,hi⟩).val else 0
  refine ⟨f,?_,?_⟩
  · intro i hi j hj eq
    change i ∈ I at hi
    change j ∈ I at hj
    simp only [f,dite_eq_left hi,dite_eq_left hj] at eq
    have hh := (enumerate T).symm.injective (show e ⟨i,hi⟩ = e ⟨j,hj⟩ from Subtype.ext eq)
    have hn : (enumerate I ⟨i,hi⟩).val = (enumerate I ⟨j,hj⟩).val := congrArg (Fin.val (n:=T.card)) hh
    exact congrArg Subtype.val ((enumerate I).injective (Fin.ext hn))
  intro i hi
  simp only [f,dite_eq_left hi]
  exact (e ⟨i,hi⟩).property

structure Extend (I T : Scope) (p f : Word) : Prop where
  inj : Set.InjOn f I
  mem : ∀ i ∈ I, f i ∈ T
  same : ∀ i ∈ I, p i ∈ T → f i = p i

theorem extend_one (hp : Set.InjOn p I) (h : I.card ≤ T.card) :
    ∃ f, Extend I T p f := by
  let A := I.filter (fun i => p i ∈ T)
  have ai : A ⊆ I := filter_subset _ _
  have sub : A.image p ⊆ T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  have room : (I \ A).card ≤ (T \ A.image p).card := by
    rw [card_sdiff_of_subset ai,card_sdiff_of_subset sub,card_image_of_injOn (hp.mono ai)]
    omega
  obtain ⟨e,he,me⟩ := extend_labels room
  let f := fun i => if i ∈ A then p i else e i
  have ne (i : ℕ) (hi : i ∈ A) (j : ℕ) (hj : j ∈ I) (nj : j ∉ A) : e j ≠ p i := by
    intro eq
    exact (mem_sdiff.mp (me j (mem_sdiff.mpr ⟨hj,nj⟩))).2 (eq.symm ▸ mem_image_of_mem p hi)
  refine ⟨f,?_,?_,?_⟩
  · intro i hi j hj eq
    by_cases oi : i ∈ A <;> by_cases oj : j ∈ A <;>
      simp only [f,oi,oj,ite_true,ite_false] at eq
    · exact hp hi hj eq
    · exact False.elim (ne i oi j hj oj eq.symm)
    · exact False.elim (ne j oj i hi oi eq)
    exact he (mem_sdiff.mpr ⟨hi,oi⟩) (mem_sdiff.mpr ⟨hj,oj⟩) eq
  · intro i hi
    unfold f
    split
    · exact (mem_filter.mp ‹i ∈ A›).2
    exact (mem_sdiff.mp (me i (mem_sdiff.mpr ⟨hi,‹i ∉ A›⟩))).1
  intro i hi mi
  exact ite_eq_left (show i ∈ A from mem_filter.mpr ⟨hi,mi⟩)

theorem fresh_of_lt {A B : Scope} (h : A.card < B.card) : ∃ i ∈ B, i ∉ A := by
  by_contra! bad
  exact h.not_ge (card_le_card fun i hi => bad i hi)

theorem Extend.spare {f : Word} (e : Extend I T p f) (h : I.card < T.card) :
    ∃ y ∈ T, (∀ i ∈ I, f i ≠ y) ∧ (∀ i ∈ I, p i ≠ y) := by
  obtain ⟨y,hy,ny⟩ := fresh_of_lt (lt_of_le_of_lt (show (I.image f).card ≤ I.card from card_image_le) h)
  refine ⟨y,hy,fun i hi eq => ny (mem_image.mpr ⟨i,hi,eq⟩),?_⟩
  intro i hi eq
  exact ny (mem_image.mpr ⟨i,hi,(e.same i hi (eq.symm ▸ hy)).trans eq⟩)

theorem Extend.safe {f : Word} (e : Extend I T p f)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) : f i ≠ p j := by
  intro eq
  exact ne (e.inj hi hj (eq.trans (e.same j hj (eq ▸ e.mem i hi)).symm))

/-- The selected positions need not be distinct. -/
theorem grids {B T : ℕ → Scope} {p : ℕ → Word} {M I W : Scope}
    (holes : ∀ i ∈ I, (B i).card < W.card)
    (inj : ∀ q ∈ M, Set.InjOn (p q) I)
    (room : ∀ q ∈ M, I.card ≤ (T q).card) :
    ∃ z : Word, (∀ i ∈ I, z i ∈ W) ∧
      ∃ g : ℕ → Word, (∀ q ∈ M, Extend I (T q) (p q) (g q)) ∧
        ∀ i ∈ I, ∀ q ∈ M, ∀ j ∈ I, z i ∈ B j → g q i ≠ p q j := by
  choose! z hz nz using fun i hi => fresh_of_lt (holes i hi)
  choose! g hg using fun q hq => extend_one (inj q hq) (room q hq)
  refine ⟨z,hz,g,hg,fun i hi q hq j hj bad => (hg q hq).safe hi hj ?_⟩
  exact fun eq => nz i hi (eq.symm ▸ bad)

end
end Erdos1189.Dense.Kc
