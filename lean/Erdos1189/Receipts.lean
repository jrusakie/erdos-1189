import Erdos1189.Evaluate
/-! An upper certificate uses one minimum-cardinality transfer on the
given support. The lower certificate consists only of shorter positives.
One run on a possibly larger box already yields both. -/
namespace Erdos1189.Transport.Direct
open Finset Grid
variable {A B C D G M R U T : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}


def attains (k t : ℕ) (A : Mask) :=
  decide (A.card = k ∧ height A = t ∧ (∀ i ∈ A, 1 < i) ∧ A ∈ batch k A)

theorem attains_iff : attains k n A = true ↔
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ height A = n := by
  unfold attains
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨e,u,q,c⟩
    obtain ⟨_,l,w,t⟩ := batch_info q c
    refine ⟨⟨w,fun B m h => ?_⟩,e,u⟩
    exact (card_lt_card m).not_ge (t _ m.1 ((card_le_card m.1).trans l) h)
  · rintro ⟨w,e,u⟩
    have g : (batch k A).Nonempty :=
      Classical.byContradiction fun z => (batch_empty w.1.1).mp z _ Subset.rfl e.le w.1
    obtain ⟨B,h⟩ := g
    obtain ⟨s,_,v⟩ := batch_mem w.1.1 h
    have y : B = A := s.eq_of_not_ssubset fun m => w.2 _ m v
    exact ⟨e,u,w.1.1,y ▸ h⟩

def denies (k x : ℕ) (P : Collection) :=
  decide ((∀ C ∈ P, Wins k C ∧ C.card < k) ∧ ¬(survey k P (pool x)).Nonempty)

theorem denies_iff : denies k x P = true ↔
    Positive k P ∧ ¬(survey k P (pool x)).Nonempty := by
  unfold denies
  rw [decide_eq_true_iff]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h C m => ⟨(wins_iff.mp (h C m).1).1,(h C m).2⟩,
    fun h C m => ⟨wins_iff.mpr ⟨(h C m).1,(h C m).2.le⟩,(h C m).2⟩⟩

theorem denies_bound (h : denies k x P = true) : ∀ i ∈ largestModulus k, x < i :=
  survey_none (denies_iff.mp h).1 (denies_iff.mp h).2

theorem before (p : Positive k P) (m : A ∈ survey k P (pool x))
    (l : n < height A) : denies k n P = true := by
  obtain ⟨⟨⟨s,_,_⟩,_⟩,t⟩ := survey_spec (pool_labels x) m
  have b : n ≤ x := l.le.trans
    (height_le fun _ h => (mem_Icc.mp (mem_filter.mp (s h)).1).2)
  apply denies_iff.mpr
  refine ⟨p,?_⟩
  rintro ⟨B,h⟩
  obtain ⟨⟨u,a,w⟩,g⟩ := (survey_spec (pool_labels n) h).1
  have d : B ⊆ pool x := by
    intro i e
    obtain ⟨v,j⟩ := mem_filter.mp (u e)
    obtain ⟨lo,hi⟩ := mem_Icc.mp v
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi.trans b⟩,fun r h => (j _ h).trans b⟩
  exact l.not_ge ((t _ ⟨⟨d,a,w⟩,g⟩).1.trans
    (height_le fun _ q => (mem_Icc.mp (mem_filter.mp (u q)).1).2))


theorem learned_pair (e : insideBox k x = some A) :
    attains k (height A) A = true ∧ denies k (height A-1) (assess k x).1 = true := by
  obtain ⟨w,c,_,_⟩ := optimal e
  obtain ⟨p,h⟩ := final_data k x
  rw [e] at h
  change A ∈ survey k (assess k x).1 (pool x) ∧ A.card = k at h
  have pos : 1 < height A := w.1.1 _ (at_height w.1.nonempty).1
  exact ⟨attains_iff.mpr ⟨w,c,rfl⟩,before p h.1 (by omega)⟩

theorem pair_sound (u : attains k n A = true) (d : denies k (n-1) P = true) :
    IsLeast (largestModulus k) n := by
  obtain ⟨w,c,rfl⟩ := attains_iff.mp u
  refine ⟨⟨A,w,c,at_height w.1.nonempty⟩,fun i m => ?_⟩
  have := denies_bound d _ m
  omega

theorem certificate : IsLeast (largestModulus k) n ↔
    ∃ A P, attains k n A = true ∧ denies k (n-1) P = true := by
  constructor
  · intro l
    cases e : insideBox k n with
    | none => exact ((no_answer e _ l.1).false).elim
    | some A =>
      have u := learned_pair e
      exact ⟨A,_,(optimal e).2.2.2.unique l ▸ u⟩
  · rintro ⟨A,P,a,p⟩
    exact pair_sound a p

theorem complete_denial : (∀ i ∈ largestModulus k, x < i) ↔ ∃ P, denies k x P = true := by
  constructor
  · intro b
    cases e : insideBox k x with
    | none =>
      obtain ⟨p,t⟩ := final_data k x
      rw [e] at t
      exact ⟨_,denies_iff.mpr ⟨p,t⟩⟩
    | some A =>
      obtain ⟨_,_,u,l⟩ := optimal e
      exact ((b _ l.1).not_ge u).elim
  · rintro ⟨P,h⟩
    exact denies_bound h

end Erdos1189.Transport.Direct
