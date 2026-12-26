import Erdos1189.Receipts
/-! An obstruction on *all* covering sets of degree at most k, with
no smoothness or membership in the pool assumed of the input. -/
namespace Erdos1189.Transport.Direct
open Finset Grid
variable {A B C D G M R U T : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}


def FreeHeights (k : ℕ) (P : Collection) : Set ℕ :=
  {z | ∃ A, IsCoveringSet A ∧ A.card ≤ k ∧ ¬blockedBy P A ∧ height A = z}

theorem reduce_height (m : n ∈ FreeHeights k P) (u : n ≤ x) :
    ∃ B, OpenDemand k P (pool x) B ∧ height B ≤ n := by
  obtain ⟨A,w,e,c,rfl⟩ := m
  obtain ⟨B,s,h⟩ := reduce_to_irreducible w
  have t : height B ≤ height A := height_le fun _ i => below_height (s i)
  exact ⟨B,⟨⟨pool_mem h (fun _ i => (below_height i).trans (t.trans u)),
    (card_le_card s).trans e,h.1⟩,fun l => c (l.trans (sub_leads s))⟩,t⟩

theorem hits_all : denies k x P = true ↔ Positive k P ∧
    ∀ A, IsCoveringSet A → A.card ≤ k → height A ≤ x → blockedBy P A := by
  rw [denies_iff]
  apply and_congr_right
  intro _
  constructor
  · intro j A w e h
    by_contra l
    obtain ⟨B,b,_⟩ := reduce_height (k:=k) (P:=P) (n:=height A) ⟨A,w,e,l,rfl⟩ h
    exact j (survey_live (pool_labels x) b)
  · rintro a ⟨B,m⟩
    obtain ⟨⟨s,e,w⟩,g⟩ := (survey_spec (pool_labels x) m).1
    exact g (a _ w e (height_le fun _ z => (mem_Icc.mp (mem_filter.mp (s z)).1).2))

theorem survives (p : Positive k P) : largestModulus k ⊆ FreeHeights k P := by
  rintro i ⟨A,h,c,e⟩
  exact ⟨A,h.1,c.le,(p.open_of h c Subset.rfl).2.2,(at_height h.1.nonempty).unique e⟩

theorem free_first (m : A ∈ survey k P (pool x)) :
    IsLeast (FreeHeights k P) (height A) := by
  obtain ⟨⟨⟨s,e,w⟩,g⟩,y⟩ := survey_spec (pool_labels x) m
  refine ⟨⟨A,w,e,g,rfl⟩,fun n h => ?_⟩
  rcases le_total n x with t|t
  · obtain ⟨B,b,c⟩ := reduce_height h t
    exact (y B b).1.trans c
  exact (height_le fun _ i => (mem_Icc.mp (mem_filter.mp (s i)).1).2).trans t

def levels (k : ℕ) := {y | ∃ P, Positive k P ∧ IsLeast (FreeHeights k P) y}

theorem dual_exact (h : IsLeast (largestModulus k) n) :
    IsGreatest (levels k) n := by
  refine ⟨?_,?_⟩
  · obtain ⟨A,P,c,d⟩ := certificate.mp h
    have p := (hits_all.mp d).1
    refine ⟨P,p,survives p h.1,?_⟩
    rintro z ⟨B,w,e,f,rfl⟩
    have : ¬height B ≤ n-1 := fun v => f ((hits_all.mp d).2 B w e v)
    omega
  · rintro y ⟨P,p,l⟩
    exact l.2 (survives p h.1)

end Erdos1189.Transport.Direct
