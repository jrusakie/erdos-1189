import Erdos1189.HereditaryRank
import Erdos1189.Frontier
import Erdos1189.OnlyShort
/-! Greedy omission in opposite orders isolates the lowest optimum and a strongest generator. -/
namespace Erdos1189.Row
open Finset Erdos1189.Span Erdos1189.Phase
variable {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : ℂ}

open Grid Transport Transport.Direct
variable {A B C G W : Mask} {P F : Collection} {x : ℕ}
    {Q : Mask → Prop} [DecidablePred Q] {R : Mask → Prop} {rel : ℕ → ℕ → Prop}

def Dominant (rel : ℕ → ℕ → Prop) (R : Mask → Prop) (A : Mask) :=
  ∀ B, R B → ∀ d ∈ A, d ∉ B → ∃ b ∈ B, b ∉ A ∧ rel b d

theorem priority (spec : ∀ D, Q D ↔ ∃ A ⊆ D, R A) (D : Mask)
    (l : List ℕ) (ord : l.Pairwise rel) :
    let A := Scalar.trim Q l D
    A ⊆ D ∧ ∀ B ⊆ D, R B → ∀ d ∈ A, d ∈ l → d ∉ B → ∃ b ∈ B, b ∉ A ∧ rel b d := by
  induction l generalizing D with
  | nil => simp [Scalar.trim]
  | cons i l ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp ord
    simp only [Scalar.trim]
    split
    · obtain ⟨s,t⟩ := ih (D.erase i) q
      refine ⟨s.trans (erase_subset ..),fun B u r d m e n => ?_⟩
      have g := (List.mem_cons.mp e).resolve_left (mem_erase.mp (s m)).1
      by_cases y : i ∈ B
      · exact ⟨i,y,fun w => (mem_erase.mp (s w)).1 rfl,p d g⟩
      exact t B (subset_erase.mpr ⟨u,y⟩) r d m g n
    next f =>
      obtain ⟨s,t⟩ := ih D q
      refine ⟨s,fun B u r d m e n => ?_⟩
      rcases List.mem_cons.mp e with rfl|e
      · exact (f ((spec _).mpr ⟨B,subset_erase.mpr ⟨u,n⟩,r⟩)).elim
      exact t B u r d m e n

theorem greedy (spec : ∀ D, Q D ↔ ∃ A ⊆ D, R A) (live : Q U)
    (l : List ℕ) (all : ∀ i ∈ U, i ∈ l) (ord : l.Pairwise rel) :
    let A := Scalar.trim Q l U
    A ⊆ U ∧ R A ∧ Dominant rel (fun B => B ⊆ U ∧ R B) A := by
  obtain ⟨s,t⟩ := Scalar.trim_ok (l:=l) spec live (fun _ _ _ i m n => (n (all i m)).elim)
  exact ⟨s,t,fun B m d h w => (priority spec U l ord).2 B m.1 m.2 d h (all _ (s h)) w⟩

theorem Dominant.least (p : Dominant (· ≥ ·) R A) (v : R B) : height A ≤ height B := by
  apply height_le
  intro i m
  by_cases u : i ∈ B
  · exact below_height u
  obtain ⟨b,t,_,g⟩ := p _ v _ m u
  exact g.trans (below_height t)

theorem Dominant.strongest (p : Dominant (· ≤ ·) R A) (v : R B)
    (q : Leads B A) (h : ∀ i ∈ B, 1 < i) : B = A := by
  symm
  apply eq_of_subset_of_card_le _ q.card
  by_contra n
  have y := sdiff_nonempty.mpr n
  obtain ⟨i,m,e⟩ := exists_min_image (A \ B) id y
  obtain ⟨a,u⟩ := mem_sdiff.mp m
  obtain ⟨b,t,g,r⟩ := p _ v i a u
  have l : b < i := lt_of_le_of_ne r (fun z => u (z ▸ t))
  have s : upto A b ⊂ upto B b := by
    refine ⟨fun d z => ?_,fun f => g (mem_upto.mp (f (mem_upto.mpr ⟨t,le_rfl⟩))).1⟩
    obtain ⟨j,w⟩ := mem_upto.mp z
    refine mem_upto.mpr ⟨?_,w⟩
    by_contra c
    exact (w.trans_lt l).not_ge (e d (mem_sdiff.mpr ⟨j,c⟩))
  apply (card_lt_card s).not_ge
  apply le_trans (q (upto B b) (mem_powerset.mpr (filter_subset _ _)))
  apply card_le_card
  intro d m
  obtain ⟨j,c,t,k⟩ := mem_lower.mp m
  obtain ⟨z,w⟩ := mem_upto.mp t
  exact mem_upto.mpr ⟨j,(Nat.le_of_dvd (zero_lt_one.trans (h c z)) k).trans w⟩
end Erdos1189.Row
