import Erdos1189.DigitBound
import Erdos1189.Probe

/-! Recover an extreme unanswered choice without carrying weights in
the binary arithmetic. Try omissions in decreasing numerical order. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B U : Mask} {d k z : ℕ} {P N : Collection}

def UnknownAt (k : ℕ) (U : Mask) (P N : Collection) (A : Mask) :=
  OpenAt k U P A ∧ ¬excludedBy N A

theorem UnknownAt.inc (a : UnknownAt k A P N B) (s : A ⊆ U) :
    UnknownAt k U P N B := ⟨⟨a.1.1.trans s,a.1.2⟩,a.2⟩

theorem unknown_iff : ¬balanced U P N k ↔ ∃ A, UnknownAt k U P N A := by
  rw [balanced_iff]
  simp [Screen,UnknownAt]

def lex (k : ℕ) (P N : Collection) : List ℕ → Mask → Mask
  | [], U => U
  | d :: l, U =>
    if balanced (U.erase d) P N k then lex k P N l U
    else lex k P N l (U.erase d)

theorem lex_ok {l : List ℕ} (h : ¬balanced U P N k)
    (valid : ∀ a ∈ U, 1 < a) (ord : List.Pairwise (· ≥ ·) l)
    (fix : ∀ A, UnknownAt k U P N A → ∀ d ∈ U, d ∉ l → d ∈ A) :
    let A := lex k P N l U
    UnknownAt k U P N A ∧ ∀ B, UnknownAt k U P N B → Leads A B → B = A := by
  induction l generalizing U with
  | nil =>
    obtain ⟨A,w⟩ := unknown_iff.mp h
    have e : A = U := Subset.antisymm w.1.1 (fun {d} md => fix A w d md (by simp))
    exact ⟨e ▸ w,fun B m _ => Subset.antisymm m.1.1 (fun {d} md =>
      fix B m d md (by simp))⟩
  | cons d l ih =>
    obtain ⟨ge,p⟩ := List.pairwise_cons.mp ord
    dsimp only [lex]
    split
    · rename_i blocked
      apply ih h valid p
      intro A w a m na
      by_cases e : a = d
      · subst a
        by_contra ng
        exact (unknown_iff.mpr ⟨_,⟨subset_erase.mpr ⟨w.1.1,ng⟩,w.1.2⟩,w.2⟩) blocked
      · exact fix A w a m (by simp [e,na])
    · rename_i pass
      obtain ⟨w,higher⟩ := ih pass (fun i a => valid _ (mem_of_mem_erase a)) p
        (fun A w a m na => fix A (w.inc (erase_subset _ _)) a (mem_of_mem_erase m)
          (by simp only [List.mem_cons,not_or]; exact ⟨(mem_erase.mp m).1,na⟩))
      refine ⟨w.inc (erase_subset _ _),fun B u g => higher B ⟨⟨?_,u.1.2⟩,u.2⟩ g⟩
      refine subset_erase.mpr ⟨u.1.1,?_⟩
      intro b
      let A := lex k P N l (U.erase d)
      have nd : d ∉ A := fun m => (mem_erase.mp (w.1.1 m)).1 rfl
      obtain ⟨f,inj,route⟩ := g.cancel.route
      have sub : A \ B ⊆ U := sdiff_subset.trans (w.1.1.trans (erase_subset _ _))
      have image : (A \ B).image f = B \ A := by
        apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i m => (route i m).1)
        rw [card_image_of_injOn inj]
        have c : A.card = B.card := w.1.2.1.trans u.1.2.1.symm
        rw [card_sdiff,card_sdiff,inter_comm A B,c]
      obtain ⟨a,m,eq⟩ := mem_image.mp (show d ∈ (A \ B).image f from
        image.symm ▸ (mem_sdiff.mpr ⟨b,nd⟩))
      have am := sub m
      have dv := (route _ m).2
      have le : d ≤ a := eq ▸ Nat.le_of_dvd (zero_lt_one.trans (valid _ am)) dv
      have ne : a ≠ d := (mem_erase.mp (w.1.1 (mem_sdiff.mp m).1)).1
      have no : a ∉ d :: l := by
        simp only [List.mem_cons,not_or]
        exact ⟨ne,fun o => ne ((ge a o).antisymm le)⟩
      exact (mem_sdiff.mp m).2 (fix B u a am no)

def binaryProbe (k : ℕ) (U : Mask) (P N : Collection) : Option Mask :=
  if balanced U P N k then none else some (lex k P N (U.sort (· ≥ ·)) U)

theorem binary_none : binaryProbe k U P N = none ↔ Screen k U P N := by
  simp [binaryProbe,balanced_iff]

theorem binary_ok (valid : ∀ a ∈ U, 1 < a) (hit : binaryProbe k U P N = some A) :
    Rim k U P A ∧ ¬excludedBy N A := by
  unfold binaryProbe at hit
  split at hit
  · contradiction
  · obtain ⟨w,t⟩ := lex_ok ‹_› valid (pairwise_sort U (· ≥ ·))
      (fun _ _ i m n => False.elim (n ((mem_sort _).mpr m)))
    rw [Option.some.inj hit] at w t
    exact ⟨⟨w.1,fun B u g => t B ⟨u,fun x => w.2 (g.excluded x)⟩ g⟩,w.2⟩

end Erdos1189.Transport
