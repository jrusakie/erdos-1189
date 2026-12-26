import Erdos1189.Edges

/-! A rank-only decision diagram for the two-sided test. Side P uses
downward-closed systems of matchable subsets. Side N uses upward-closed
systems of targets. The two sides update in opposite directions. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D U : Mask} {d b k : ℕ} {P N : Collection}

theorem left_step (h : d ∉ A) : Leads C (insert d A) ↔
    Leads C A ∨ ∃ q ∈ C, d ∣ q ∧ Leads (C.erase q) A := by
  constructor
  · intro l
    by_cases b : Leads C A
    · exact Or.inl b
    · exact Or.inr (l.reserve b)
  · rintro (g|⟨q,_,v,w⟩)
    · exact g.trans (sub_leads (subset_insert d A))
    · exact w.add v h

theorem right_step (h : d ∉ A) : Leads (insert d A) D ↔
    ∃ q ∈ D, q ∣ d ∧ Leads A (D.erase q) := by
  constructor
  · intro l
    obtain ⟨f,inj,ok⟩ := l.route
    have dm := mem_insert_self d A
    refine ⟨f d,(ok d dm).1,(ok d dm).2,Route.leads (f:=f)
        ⟨inj.mono (show (↑A : Set ℕ) ⊆ (↑(insert d A) : Set ℕ) from subset_insert _ _),?_⟩⟩
    intro a ma
    have m : a ∈ insert d A := mem_insert_of_mem ma
    exact ⟨mem_erase.mpr ⟨fun e => h (inj m dm e ▸ ma),(ok a m).1⟩,(ok a m).2⟩
  · rintro ⟨q,m,v,g⟩
    have e : (insert d A).erase d = A := erase_insert h
    rw [←e] at g
    have z := g.add v (notMem_erase q D)
    rwa [insert_erase m] at z

def pieces (P : Collection) : Collection := P.biUnion powerset

theorem piece_mem : C ∈ pieces P ↔ ∃ B ∈ P, C ⊆ B := by simp [pieces]

theorem piece_erase (m : C ∈ pieces P) (q : ℕ) : C.erase q ∈ pieces P := by
  obtain ⟨B,h,s⟩ := piece_mem.mp m
  exact piece_mem.mpr ⟨B,h,(erase_subset _ _).trans s⟩

abbrev Signature := ℕ × ℕ × Collection × Collection

def summary (P N : Collection) (A : Mask) : Signature :=
  (A.card,∑ a ∈ A, a,(pieces P).filter (fun C => Leads C A),
    (pieces N).filter (fun D => Leads A D))

def advance (P N : Collection) (d : ℕ) (s : Signature) : Signature :=
  (s.1+1,d+s.2.1,
    (pieces P).filter (fun C => C ∈ s.2.2.1 ∨ ∃ q ∈ C, d ∣ q ∧ C.erase q ∈ s.2.2.1),
    (pieces N).filter (fun D => ∃ q ∈ D, q ∣ d ∧ D.erase q ∈ s.2.2.2))

theorem advance_eq (P N : Collection) (h : d ∉ A) :
    advance P N d (summary P N A) = summary P N (insert d A) := by
  simp only [advance,summary,card_insert_of_notMem h,sum_insert h,Prod.mk.injEq,true_and]
  constructor
  · apply filter_congr
    intro C mc
    rw [left_step h,mem_filter, and_iff_right mc]
    exact or_congr_right (exists_congr fun q => and_congr_right fun _ =>
      and_congr_right fun _ => mem_filter.trans (and_iff_right (piece_erase mc q)))
  · apply filter_congr
    intro D md
    rw [right_step h]
    exact exists_congr fun q => and_congr_right fun _ =>
      and_congr_right fun _ => mem_filter.trans (and_iff_right (piece_erase md q))

def unanswered (k : ℕ) (P N : Collection) (s : Signature) :=
  s.1 = k ∧ Disjoint P s.2.2.1 ∧ Disjoint N s.2.2.2

instance (k P N s) : Decidable (unanswered k P N s) := by unfold unanswered; infer_instance

theorem unanswered_iff (k : ℕ) (P N : Collection) (A : Mask) :
    unanswered k P N (summary P N A) ↔ A.card = k ∧ ¬blockedBy P A ∧ ¬excludedBy N A := by
  simp only [unanswered,summary,disjoint_left,mem_filter]
  constructor
  · rintro ⟨c,p,n⟩
    refine ⟨c,?_,?_⟩
    · rintro ⟨C,m,g⟩
      exact p m ⟨piece_mem.mpr ⟨C,m,Subset.rfl⟩,g⟩
    · rintro ⟨C,m,g⟩
      exact n m ⟨piece_mem.mpr ⟨C,m,Subset.rfl⟩,g⟩
  · rintro ⟨c,p,n⟩
    exact ⟨c,fun {C} m g => p ⟨C,m,g.2⟩,fun {C} m g => n ⟨C,m,g.2⟩⟩

end Erdos1189.Transport
