import Erdos1189.HullPrice
import Erdos1189.BinCost

namespace Erdos1189.Shell.Hull
open Finset Grid Transport Direct
open scoped Classical
noncomputable section

variable {k x n : ℕ} {B : Mask}

/-! Use the exact single-label test before any search for covers.
The expression for the working pool involves only factorization. -/

def stockAt (x : ℕ) := (Icc 2 x).filter (fun d => price d ≤ x)

theorem stock_eq (x : ℕ) : stockAt x = labels x := by
  ext d
  constructor
  · intro l
    obtain ⟨u,v⟩ := mem_filter.mp l
    exact (price_iff (mem_Icc.mp u).1).mp v
  · intro l
    obtain ⟨a,b,_⟩ := mem_labels.mp l
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,(price_iff a).mpr l⟩

theorem stock_iff (x d : ℕ) : d ∈ stockAt x ↔
    ∃ S, IsIrreducibleCoveringSet S ∧ d ∈ S ∧ ∀ i ∈ S, i ≤ x := by
  rw [stock_eq,exact_labels]

theorem covers {A : Mask} (h : IsIrreducibleCoveringSet A) (v : ∀ i ∈ A, i ≤ x) :
    A ⊆ stockAt x := by rw [stock_eq]; exact necessary h v

theorem valid (x i : ℕ) (l : i ∈ stockAt x) : 1 < i := (mem_Icc.mp (mem_filter.mp l).1).1

theorem sub (x : ℕ) : stockAt x ⊆ pool x := by
  intro i l
  obtain ⟨S,h,m,v⟩ := (stock_iff _ _).mp l
  exact pool_mem h v m

attribute [local irreducible] Split.survey Grid.Stream.query

@[irreducible] def box (k x : ℕ) := Split.survey k ((stockAt x).card+1) ∅ (stockAt x)

@[irreducible] def read (k x : ℕ) : Option Mask :=
  if h : (box k x).Nonempty then some (readOne (box k x) h) else none

theorem lower (m : n ∈ largestModulus k) (t : n ≤ x) :
    ∃ B ∈ box k x, height B ≤ n := by
  obtain ⟨A,h,c,e⟩ := m
  have v := covers h (fun i a => (e.2 a).trans t)
  rw [←(at_height h.1.nonempty).unique e,box]
  exact Split.survey_complete (valid x) (Nat.lt_succ_self (stockAt x).card) h c (empty_subset A) v

theorem read_ok (z : read k x = some B) :
    IsIrreducibleCoveringSet B ∧ B.card = k ∧ height B ≤ x ∧
      IsLeast (largestModulus k) (height B) := by
  have m : B ∈ box k x := by
    unfold read at z
    split at z
    next h =>
      obtain rfl := Option.some.inj z
      exact (readOne_info h).1
    · contradiction
  have m₁ := m
  rw [box] at m₁
  obtain ⟨w,c,s⟩ := Split.survey_sound (valid x) m₁
  have r : height B ≤ x := height_le fun _ i => (mem_Icc.mp (mem_filter.mp (s i)).1).2
  refine ⟨w,c,r,⟨B,w,c,at_height w.1.nonempty⟩,fun n h => ?_⟩
  rcases le_total n x with t|t
  · obtain ⟨A,a,v⟩ := lower h t
    have q : (box k x).card ≤ 1 := by rw [box]; exact Split.survey_small _ _ _ _
    have e : B = A := card_le_one.mp q B m A a
    rwa [e]
  exact r.trans t

def fees (k x : ℕ) :=
  Split.chargeTree (Grid.Stream.meter k) k ((stockAt x).card+1) ∅ (stockAt x)

theorem bill (k x : ℕ) : fees k x ≤ ∑ A ∈ Tiling.band ∅ (pool x), Grid.Stream.meter k A := by
  refine (Split.chargeTree_le _ (valid x) (empty_subset _) _ _).trans
    (sum_le_sum_of_subset ?_)
  intro A h
  exact Tiling.mem_band.mpr ⟨empty_subset _,(Tiling.mem_band.mp h).2.trans (sub x)⟩

end
end Erdos1189.Shell.Hull
