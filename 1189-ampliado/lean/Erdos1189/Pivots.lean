import Erdos1189.Arithmetic

/-! Generating only the states needed for inclusion-minimal outputs.
A move names an unused modulus. The least remaining hole fixes its mark. -/
namespace Erdos1189.Grid
open Finset

def walk (W U : Mask) (c : Price) (K E : ℕ) : ℕ → State → Finset State
  | 0,s => {s}
  | n+1,s =>
    let H := W \ s.2.1
    if h : H.Nonempty then
      (U \ s.1).biUnion fun d =>
        let t := put W c d (H.min' h % d) s
        if legal K E t then walk W U c K E n t else ∅
    else {s}

def start : State := (∅,∅,0)
def sparse (W U : Mask) (c : Price) (K E : ℕ) :=
  finish W (walk W U c K E K start)

theorem step_in {W U : Mask} {c : Price} {K E d z : ℕ} {s : State}
    (hs : s ∈ table W U full c K E) (hd : d ∈ U \ s.1) (pos : 0 < d)
    (legal' : legal K E (put W c d (z % d) s)) :
    put W c d (z % d) s ∈ table W U full c K E := by
  obtain ⟨_,sub,a,ha,e⟩ := mem_table.mp hs
  obtain ⟨du,ds⟩ := mem_sdiff.mp hd
  let f := Function.update a d (z%d)
  have f1 : f d = z%d := by simp [f]
  have f2 (i) (hi : i ∈ s.1) : f i = a i :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  apply mem_table.mpr
  refine ⟨legal',insert_subset du sub,f,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · rw [f1]; exact mem_range.mpr (Nat.mod_lt _ pos)
    · rw [f2 i hi]; exact ha _ hi
  · change put W c d _ s = record W c (insert d s.1) f
    rw [record_insert W c f ds,f1,record_congr f2,← e]

theorem walk_in {W U : Mask} {c : Price} {K E : ℕ}
    (pos : ∀ d ∈ U, 0 < d) (n) {s : State} (hs : s ∈ table W U full c K E) :
    walk W U c K E n s ⊆ table W U full c K E := by
  induction n generalizing s with
  | zero => simpa [walk]
  | succ n ih =>
    rw [walk]
    dsimp only
    split
    · refine biUnion_subset.mpr fun d hd => ?_
      split
      · exact ih (step_in hs hd (pos _ (mem_sdiff.mp hd).1) ‹_›)
      · exact empty_subset _
    · exact singleton_subset_iff.mpr hs

theorem start_in (W U : Mask) (c : Price) (K E : ℕ) :
    start ∈ table W U full c K E := by
  refine mem_table.mpr ⟨by simp [legal,start],empty_subset _,fun _ => 0,
    by simp [start],by simp [start,record,paint,bill]⟩

theorem sparse_sub {W U : Mask} {c : Price} {K E : ℕ} (pos : ∀ d ∈ U, 0 < d) :
    sparse W U c K E ⊆ finish W (table W U full c K E) := by
  exact image_mono _ (filter_subset_filter _ (walk_in pos K (start_in W U c K E)))


theorem walk_complete {W U B : Mask} {c : Price} {K E : ℕ} {a : Choice}
    (sub : B ⊆ U) (cap : B.card ≤ K) (sol : Solves W B a) (pay : bill c B a ≤ E)
    (n) {S : Mask} (sb : S ⊆ B) (size : B.card ≤ n+S.card) :
    ∃ T ⊆ B, T ∈ finish W (walk W U c K E n (record W c S a)) := by
  induction n generalizing S with
  | zero =>
    have eq := eq_of_subset_of_card_le sb (by omega)
    subst S
    refine ⟨B,Subset.rfl,mem_image.mpr ⟨record W c B a,
      mem_filter.mpr ⟨by simp [walk],?_⟩,rfl⟩⟩
    exact fun z hz => mem_paint.mpr ⟨hz,sol z hz⟩
  | succ n ih =>
    let H := W \ paint W S a
    by_cases h : H.Nonempty
    · let z := H.min' h
      obtain ⟨zw,zn⟩ := mem_sdiff.mp (min'_mem H h)
      obtain ⟨d,db,eq⟩ := sol z zw
      have ds : d ∉ S := fun ds => zn (mem_paint.mpr ⟨zw,d,ds,eq⟩)
      have ex : insert d S ⊆ B := insert_subset db sb
      have leg : legal K E (record W c (insert d S) a) :=
        ⟨(card_le_card ex).trans cap,(sum_le_sum_of_subset ex).trans pay⟩
      obtain ⟨T,ts,ht⟩ := ih ex (by rw [card_insert_of_notMem ds]; omega)
      obtain ⟨t,mt,et⟩ := mem_image.mp ht
      obtain ⟨inw,cover⟩ := mem_filter.mp mt
      refine ⟨T,ts,mem_image.mpr ⟨t,mem_filter.mpr ⟨?_,cover⟩,et⟩⟩
      rw [walk]
      dsimp only
      rw [show (record W c S a).2.1 = paint W S a from rfl,dite_eq_left h]
      refine mem_biUnion.mpr ⟨d,mem_sdiff.mpr ⟨sub db,ds⟩,?_⟩
      rw [eq,← record_insert W c a ds,ite_eq_left leg]
      exact inw
    · refine ⟨S,sb,mem_image.mpr ⟨record W c S a,mem_filter.mpr ⟨?_,?_⟩,rfl⟩⟩
      · rw [walk]
        dsimp only
        rw [show (record W c S a).2.1 = paint W S a from rfl,dite_eq_right h]
        exact mem_singleton_self _
      · exact fun z hz => Classical.byContradiction fun hn => h ⟨z,mem_sdiff.mpr ⟨hz,hn⟩⟩

theorem sparse_complete {W U B : Mask} {c : Price} {K E : ℕ}
    (hb : B ∈ finish W (table W U full c K E)) :
    ∃ T ⊆ B, T ∈ sparse W U c K E := by
  obtain ⟨sub,cap,a,_,sol,pay⟩ := mem_finish.mp hb
  have eq : start = record W c ∅ a := by simp [start,record,paint,bill]
  rw [sparse,eq]
  exact walk_complete sub cap sol pay K (empty_subset _) (by simpa using cap)

end Erdos1189.Grid
