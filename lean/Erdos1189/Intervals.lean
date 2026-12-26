import Erdos1189.Bills

/-! Price the two sides independently after assigning just the common
part. Every integer between the two resulting bounds is realized. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D U S T V W : Mask} {d k x L : ℕ} {R Q : Needs}

def zone (U : Mask) (Q : Needs) := U ∩ area Q
def overlap (U : Mask) (R Q : Needs) := zone U R ∩ zone U Q
def solo (U : Mask) (R Q : Needs) := zone U R \ zone U Q
def lowEnd (U : Mask) (R Q : Needs) (S : Mask) :=
  price (U.card+1) R S (solo U R Q)
def spend (U : Mask) (R Q : Needs) (S : Mask) :=
  lowEnd U Q R (overlap U R Q \ S)

def Bands (U : Mask) (R Q : Needs) (k : ℕ) :=
  ∃ S ∈ (overlap U R Q).powerset, lowEnd U R Q S ≤ k ∧ k + spend U R Q S ≤ U.card

instance (U R Q k) : Decidable (Bands U R Q k) := by unfold Bands; infer_instance

theorem zone_sub : zone U Q ⊆ U := inter_subset_left
theorem overlap_sub : overlap U R Q ⊆ U := inter_subset_left.trans zone_sub
theorem solo_sub : solo U R Q ⊆ U := sdiff_subset.trans zone_sub

theorem low_iff (b : S ⊆ overlap U R Q) (c : k ≤ U.card) :
    lowEnd U R Q S ≤ k ↔
      ∃ V ⊆ solo U R Q, (S ∪ V).card ≤ k ∧ meets R (S ∪ V) := by
  apply price_iff (by omega)
  refine disjoint_left.mpr fun _ e v => ?_
  exact (mem_sdiff.mp v).2 (mem_inter.mp (b e)).2

theorem low_bound (a : A ⊆ U) (m : meets R A) :
    lowEnd U R Q (A ∩ overlap U R Q) ≤ A.card := by
  apply (low_iff inter_subset_right (card_le_card a)).mpr
  let V := A ∩ solo U R Q
  refine ⟨V,inter_subset_right,card_le_card (union_subset inter_subset_left inter_subset_left),
    m.trim.mono ?_⟩
  intro d h
  obtain ⟨da,dr⟩ := mem_inter.mp h
  have v : d ∈ zone U R := mem_inter.mpr ⟨a da,dr⟩
  by_cases z : d ∈ zone U Q
  · exact mem_union_left _ (mem_inter.mpr ⟨da,mem_inter.mpr ⟨v,z⟩⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨da,mem_sdiff.mpr ⟨v,z⟩⟩)

theorem two_sides (r : S ⊆ U) (q : T ⊆ U) (d : Disjoint S T)
    (h : meets R S) (l : meets Q T) (a : S.card ≤ k) (b : k+T.card ≤ U.card) :
    ∃ A ⊆ U, A.card = k ∧ meets R A ∧ meets Q (U \ A) := by
  have rs : S ⊆ U \ T := subset_sdiff.mpr ⟨r,d⟩
  have t := card_sdiff_add_card_eq_card q
  obtain ⟨A,s,i,e⟩ := exists_subsuperset_card_eq rs a (by omega)
  refine ⟨A,i.trans sdiff_subset,e,h.mono s,l.mono ?_⟩
  exact fun _ m => mem_sdiff.mpr ⟨q m,fun v => (mem_sdiff.mp (i v)).2 m⟩

theorem bands_iff : Bands U R Q k ↔
    ∃ A ⊆ U, A.card = k ∧ meets R A ∧ meets Q (U \ A) := by
  constructor
  · rintro ⟨S,hS,r,t⟩
    have s := mem_powerset.mp hS
    let T := overlap U R Q \ S
    have z : T ⊆ overlap U Q R := by
      unfold overlap; rw [inter_comm (zone U Q) (zone U R)]; exact sdiff_subset
    obtain ⟨V,v,a,m⟩ := (low_iff s (by omega)).mp r
    obtain ⟨W,w,b,h⟩ := (low_iff (k:=U.card-k) z (by omega)).mp
      (show spend U R Q S ≤ U.card-k from by omega)
    have dis : Disjoint (S ∪ V) (T ∪ W) := by
      apply disjoint_left.mpr
      intro d e f
      rcases mem_union.mp e with e|e <;> rcases mem_union.mp f with f|f
      · exact (mem_sdiff.mp f).2 e
      · exact (mem_sdiff.mp (w f)).2 (mem_inter.mp (s e)).1
      · exact (mem_sdiff.mp (v e)).2 (mem_inter.mp (z f)).1
      · exact (mem_sdiff.mp (v e)).2 (mem_sdiff.mp (w f)).1
    exact two_sides (union_subset (s.trans overlap_sub) (v.trans solo_sub))
      (union_subset (z.trans overlap_sub) (w.trans solo_sub)) dis m h a (by omega)
  · rintro ⟨A,a,rfl,h,t⟩
    refine ⟨_,mem_powerset.mpr inter_subset_right,low_bound a h,?_⟩
    have eq : overlap U R Q \ (A ∩ overlap U R Q) = (U \ A) ∩ overlap U Q R := by
      ext d
      have z : d ∈ overlap U R Q → d ∈ U := fun e => overlap_sub e
      simp only [mem_sdiff,mem_inter,overlap] at z ⊢
      tauto
    unfold spend
    rw [eq]
    have m := low_bound (Q:=R) (show U \ A ⊆ U from sdiff_subset) t
    have c := card_sdiff_add_card_eq_card a
    omega

end Erdos1189.Transport
