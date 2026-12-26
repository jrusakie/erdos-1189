import Erdos1189.FaAnswers

/-! For a fixed exterior assignment, union over each group separately before
intersecting the sets of successful deletions. The two sides need to agree
on the exterior assignment and on the deletion being tested. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

def focus (H : Mask) (p r : ℕ) := H.filter fun z => z % p < r

def mergeMarks (O : Mask) (a b : Grid.Choice) (d : ℕ) :=
  if d ∈ O then a d else b d

def sideAnswers (D H O P : Mask) (a : Grid.Choice) :=
  (allMarks P).biUnion fun b => answers D H (O ∪ P) (mergeMarks O a b)

def splitAnswers (D H B P : Mask) (p r : ℕ) :=
  let O := D \ B
  let L := focus H p r
  (allMarks O).biUnion fun a =>
    sideAnswers D L O P a ∩ sideAnswers D (H \ L) O (B \ P) a

variable {D H O B P : Mask} {p r : ℕ} {o : Option ℕ} {a : Grid.Choice}

theorem side_of_hits (ho : o ∈ probes D) (hp : Regular P a)
    (sol : Solves H (kept (O ∪ P) o) a) :
    o ∈ sideAnswers D H O P (narrow O a) := by
  refine mem_biUnion.mpr ⟨_, narrow_marks hp, mem_answers.mpr ⟨ho,?_⟩⟩
  refine lift_hits (Subset.refl _) ?_ sol
  intro d hd
  by_cases hu : d ∈ O
  · simpa [mergeMarks,hu] using narrow_on a hu
  have ht := (mem_union.mp hd).resolve_left hu
  simpa [mergeMarks,hu] using narrow_on a ht

private theorem join_regular {b c : Grid.Choice}
    (ho : Regular (D \ B) a) (hp : Regular P b) (hq : Regular (B \ P) c) :
    Regular D (mergeMarks (D \ B) a (mergeMarks P b c)) := by
  intro d hd
  by_cases hb : d ∈ B
  · by_cases ht : d ∈ P
    · simpa [mergeMarks,hb,ht] using hp d ht
    simpa [mergeMarks,hb,ht] using hq d (mem_sdiff.mpr ⟨hb,ht⟩)
  have he := mem_sdiff.mpr ⟨hd,hb⟩
  simpa [mergeMarks,he] using ho d he

theorem split_sound (hb : B ⊆ D) (hp : P ⊆ B)
    (h : o ∈ splitAnswers D H B P p r) : totalAnswer D H o := by
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
  obtain ⟨left,right⟩ := mem_inter.mp h
  obtain ⟨b,hb',left⟩ := mem_biUnion.mp left
  obtain ⟨c,hc',right⟩ := mem_biUnion.mp right
  obtain ⟨ho,l⟩ := mem_answers.mp left
  obtain ⟨_,g⟩ := mem_answers.mp right
  let f := mergeMarks (D \ B) a (mergeMarks P b c)
  have joined : Regular D f :=
    join_regular (regular_marks ha) (regular_marks hb') (regular_marks hc')
  have sub : D \ B ⊆ D := sdiff_subset
  have ls : Solves (focus H p r) (kept D o) f := by
    refine lift_hits (union_subset sub (hp.trans hb)) ?_ l
    intro d hd
    rcases mem_union.mp hd with he|he
    · simp [f,mergeMarks,he]
    simp [f,mergeMarks,he]
  have rs : Solves (H \ focus H p r) (kept D o) f := by
    refine lift_hits (union_subset sub (sdiff_subset.trans hb)) ?_ g
    intro d hd
    rcases mem_union.mp hd with he|he
    · simp [f,mergeMarks,he]
    simp [f,mergeMarks,(mem_sdiff.mp he).2]
  refine ⟨ho,f,joined,fun z hz => ?_⟩
  by_cases hl : z ∈ focus H p r
  · exact ls z hl
  exact rs z (mem_sdiff.mpr ⟨hz,hl⟩)

end
end Erdos1189.Fixed
