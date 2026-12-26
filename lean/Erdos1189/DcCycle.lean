import Erdos1189.DcPivot

/-! Every cycle has two distinguishable surviving words. Equality forces all rows. -/
namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

def survivors (S : Scope) (R : Loaded) :=
  (box S range).filter fun x => ∀ y, Match S y x → Avoids R y

variable {S : Scope} {R : Loaded} {W : Stock} {x y : Word}

theorem mem_survivors : x ∈ survivors S R ↔
    x ∈ box S range ∧ ∀ y, Match S y x → Avoids R y := mem_filter

theorem cycle_pair (h : FitsIn (cycleStock S) R) (len : 2 ≤ S.card)
    (size : ∀ p ∈ S, 2 ≤ p) :
    ∃ x ∈ survivors S R, ∃ y ∈ survivors S R, Thin S x y := by
  obtain ⟨U,E,rfl,hu,he⟩ := split_add h
  obtain ⟨u,rfl,uh⟩ := split_sum hu
  obtain ⟨e,rfl,eh⟩ := split_sum he
  choose! L lu lc using fun p (hp : p ∈ S) => split_block (uh p hp)
  choose! K ke kc using fun j (hj : j ∈ range S.card) => split_block (eh j hj)
  let H := fun p => spare p (L p)
  have large (p : ℕ) (hp : p ∈ S) : 2 ≤ (H p).card := by
    have := size p hp
    have := spare_card p (L p)
    have := lc p hp
    unfold H
    omega
  obtain ⟨x,y,hxy,ax,ay,thin⟩ :=
    adjacent_pair len large (E:=K) (fun j hj => kc j (mem_range.mpr hj))
  have lift (z : Word) (hz : ∀ p ∈ S, z p ∈ H p) (ad : Adj S K S z) :
      cutWord S z ∈ survivors S ((∑ p ∈ S, u p) + ∑ j ∈ range S.card, e j) := by
    refine mem_survivors.mpr ⟨cutWord_mem fun p hp => ?_,?_⟩
    · exact mem_range.mpr (spare_mem.mp (hz _ hp)).1
    intro w wm
    have mw := match_trans wm (cutWord_on S z)
    refine avoid_add.mpr ⟨avoid_sum.mpr fun p hp => ?_,avoid_sum.mpr fun j hj => ?_⟩
    · rw [←lu p hp,avoid_paint]
      apply safe_of_spare
      rw [mw p hp]
      exact hz p hp
    rw [←ke j hj,avoid_paint]
    intro a ha m
    have l := bead_mem (by omega : 0 < S.card) j
    have r := bead_mem (by omega : 0 < S.card) (j+1)
    exact ad j (mem_range.mp hj) l r a ha
      (match_trans (match_pair.mpr ⟨(mw _ l).symm,(mw _ r).symm⟩) m)
  refine ⟨_,lift x (fun p hp => (hxy _ hp).1) ax,_,lift y (fun p hp => (hxy _ hp).2) ay,?_⟩
  intro p hp q hq m n
  simp only [cutWord,hp,hq,ite_true] at m n
  exact thin p hp q hq m n

theorem Thin.diff (h : Thin S x y) (len : 2 ≤ S.card) : x ≠ y := by
  rintro rfl
  exact h.no_match (Finset.Subset.refl S) len (match_refl _ _)

theorem cycle_two (h : FitsIn (cycleStock S) R) (len : 2 ≤ S.card)
    (size : ∀ p ∈ S, 2 ≤ p) : 2 ≤ (survivors S R).card := by
  obtain ⟨x,m,y,n,e⟩ := cycle_pair h len size
  exact one_lt_card.mpr ⟨x,m,y,n,e.diff len⟩

theorem add_missing (h : FitsIn W R) (k : ¬Full W R) (x : Word) :
    ∃ T : Scope, FitsIn W ((T,x) ::ₘ R) := by
  unfold FitsIn at *
  obtain ⟨U,rfl⟩ := exists_add_of_le h
  have ne : U ≠ 0 := by
    intro e
    apply k
    simp [e,Full]
  obtain ⟨T,ht⟩ := Multiset.exists_mem_of_ne_zero ne
  refine ⟨T,?_⟩
  rw [← Multiset.cons_erase ht,Multiset.add_cons,Multiset.map_cons]
  exact Multiset.cons_le_cons _ (Multiset.le_add_right _ _)

theorem cycle_exact (h : FitsIn (cycleStock S) R) (len : 2 ≤ S.card)
    (size : ∀ p ∈ S, 2 ≤ p) (sat : (survivors S R).card ≤ 2) :
    Full (cycleStock S) R ∧
    ∀ x ∈ survivors S R, ∀ y ∈ survivors S R, x ≠ y → Thin S x y := by
  obtain ⟨a,ma,b,mb,thin⟩ := cycle_pair h len size
  constructor
  · by_contra hn
    obtain ⟨T,ht⟩ := add_missing h hn a
    have sub : survivors S ((T,a) ::ₘ R) ⊆ (survivors S R).erase a := by
      intro x hx
      obtain ⟨bx,ex⟩ := mem_survivors.mp hx
      apply mem_erase.mpr
      refine ⟨?_,mem_survivors.mpr ⟨bx,?_⟩⟩
      · intro eq
        subst x
        exact ex a (match_refl _ _) ⟨(T,a),Multiset.mem_cons_self _ _,match_refl _ _⟩
      intro y matchx
      rintro ⟨r,m,k⟩
      exact ex y matchx ⟨r,Multiset.mem_cons_of_mem m,k⟩
    have he := (cycle_two ht len size).trans (card_le_card sub)
    have := card_erase_add_one ma
    omega
  have e : ({a,b} : Finset Word) = survivors S R := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ma (singleton_subset_iff.mpr mb)
    simpa [thin.diff len] using sat
  rw [←e]
  intro x hx y hy d
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact False.elim (d rfl)
  · exact thin
  · exact fun p hp q hq l r => thin p hp q hq l.symm r.symm
  exact False.elim (d rfl)

end
end Erdos1189.Dense.Dc
