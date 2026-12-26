import Erdos1189.DigitRun

/-! Interchangeable labels. The bits choose multiplicities of types,
not individual labels. -/
namespace Erdos1189.Transport.Digits
open Finset Grid
variable {A U V S T : Mask} {k d x y : ℕ} {R Q : Needs} {n a b : Counts}
  {f : ℕ → ℕ}

def tests (Q : Needs) (d : ℕ) := Q.filter (fun q => d ∈ q.1)
def first (U : Mask) (Q : Needs) (d : ℕ) :=
  let Z := U.filter fun i => tests Q i = tests Q d
  if e : Z.Nonempty then Z.min' e else 0
def groups (U : Mask) (Q : Needs) := U.image (first U Q)
def groupSize (A : Mask) (f : ℕ → ℕ) : Counts := fun d => (A.filter (fun i => f i = d)).card

theorem first_props (Q : Needs) (m : d ∈ U) :
    first U Q d ∈ U ∧ tests Q (first U Q d) = tests Q d := by
  have e : (U.filter fun i => tests Q i = tests Q d).Nonempty := ⟨d,mem_filter.mpr ⟨m,rfl⟩⟩
  simp only [first,dite_eq_left e]
  exact mem_filter.mp (min'_mem _ e)

theorem respects (m : d ∈ U) {q : Need} (w : q ∈ Q) :
    first U Q d ∈ q.1 ↔ d ∈ q.1 := by
  have e := (first_props Q m).2
  have t := Iff.of_eq (congrArg (fun F => q ∈ F) e)
  simpa only [tests,mem_filter,w,true_and] using t

theorem groups_bound (U : Mask) (Q : Needs) : (groups U Q).card ≤ 2 ^ Q.card := by
  rw [←card_powerset]
  apply card_le_card_of_injOn (tests Q) (fun _ _ => mem_powerset.mpr (filter_subset _ _))
  intro i mi j mj e
  obtain ⟨a,ma,rfl⟩ := mem_image.mp mi
  obtain ⟨b,mb,rfl⟩ := mem_image.mp mj
  have h : tests Q a = tests Q b := (first_props Q ma).2.symm.trans (e.trans (first_props Q mb).2)
  unfold first
  rw [h]

theorem total (s : A ⊆ U) (t : ∀ i ∈ U, f i ∈ V) :
    (∑ i ∈ V, groupSize A f i) = A.card :=
  (card_eq_sum_card_fiberwise (f:=f) (s:=A) (t:=V) (fun _ i => t _ (s i))).symm

theorem split (s : A ⊆ U) (f : ℕ → ℕ) (i : ℕ) :
    groupSize A f i + groupSize (U \ A) f i = groupSize U f i := by
  have e : (U \ A).filter (fun j => f j = i) =
      (U.filter (fun j => f j = i)) \ (A.filter (fun j => f j = i)) := by
    ext d; simp; tauto
  unfold groupSize
  rw [e,add_comm]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ s)

theorem ungroup (t : ∀ i ∈ V, a i + b i = groupSize U f i) :
    ∃ A ⊆ U, (∀ i ∈ V, groupSize A f i = a i) ∧
      (∀ i ∈ V, groupSize (U \ A) f i = b i) := by
  have each (i) (m : i ∈ V) : ∃ T ⊆ U.filter (fun j => f j = i), T.card = a i :=
    exists_subset_card_eq ((Nat.le_add_right _ _).trans (t _ m).le)
  choose! g sub cnt using each
  let A := V.biUnion g
  have s : A ⊆ U := by
    intro j o
    obtain ⟨i,m,v⟩ := mem_biUnion.mp o
    exact (mem_filter.mp (sub i m v)).1
  have z (i) (m : i ∈ V) : groupSize A f i = a i := by
    have e : A.filter (fun j => f j = i) = g i := by
      ext d
      constructor
      · intro w
        obtain ⟨p,h⟩ := mem_filter.mp w
        obtain ⟨j,mj,v⟩ := mem_biUnion.mp p
        exact ((mem_filter.mp (sub j mj v)).2.symm.trans h) ▸ v
      · intro w
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,m,w⟩,(mem_filter.mp (sub i m w)).2⟩
    unfold groupSize
    rw [e,cnt i m]
  refine ⟨A,s,z,fun i m => ?_⟩
  have v := split s f i
  rw [z i m,←t i m] at v
  exact Nat.add_left_cancel v


theorem meets_grouped (s : A ⊆ U) (t : R ⊆ Q) :
    meets R A ↔ satisfies (groups U Q) R (groupSize A (first U Q)) := by
  have eq (q : Need) (m : q ∈ R) :
      (∑ i ∈ groups U Q ∩ q.1, groupSize A (first U Q) i) = (A ∩ q.1).card := by
    have g : Set.MapsTo (first U Q) (↑(A ∩ q.1) : Set ℕ) (↑(groups U Q ∩ q.1) : Set ℕ) := by
      intro i mi
      obtain ⟨a,b⟩ := mem_inter.mp mi
      exact mem_inter.mpr ⟨mem_image_of_mem _ (s a),(respects (s a) (t m)).mpr b⟩
    rw [card_eq_sum_card_fiberwise g]
    apply sum_congr rfl
    intro i w
    unfold groupSize
    congr 1
    ext d
    simp only [mem_filter,mem_inter]
    refine ⟨fun z => ⟨⟨z.1,(respects (s z.1) (t m)).mp ?_⟩,z.2⟩,
      fun z => ⟨z.1.1,z.2⟩⟩
    exact z.2.symm ▸ (mem_inter.mp w).2
  unfold meets live satisfies
  exact forall_congr' fun q => forall_congr' fun m => by rw [eq q m]

theorem compressed :
    Fits (groups U (R ∪ Q)) (groupSize U (first U (R ∪ Q))) R Q k ↔
      ∃ A ⊆ U, A.card = k ∧ meets R A ∧ meets Q (U \ A) := by
  have map (i) (m : i ∈ U) : first U (R ∪ Q) i ∈ groups U (R ∪ Q) := mem_image_of_mem _ m
  constructor
  · rintro ⟨a,b,t,z,r,q⟩
    obtain ⟨A,s,ra,rb⟩ := ungroup t
    refine ⟨A,s,?_,(meets_grouped s (subset_union_left (s₂:=Q))).mpr
      (sat_congr (fun i m => (ra i m).symm) r),
      (meets_grouped (show U \ A ⊆ U from sdiff_subset) (subset_union_right (s₁:=R))).mpr
      (sat_congr (fun i m => (rb i m).symm) q)⟩
    exact (total s map).symm.trans ((sum_congr rfl ra).trans z)
  · rintro ⟨A,s,c,r,q⟩
    exact ⟨_,_,fun i _ => split s (first U (R ∪ Q)) i,(total s map).trans c,
      (meets_grouped s subset_union_left).mp r,(meets_grouped sdiff_subset subset_union_right).mp q⟩

end Erdos1189.Transport.Digits
