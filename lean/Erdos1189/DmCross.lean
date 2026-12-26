import Erdos1189.DmOccupancy

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! Minimal subsets crossing a slightly raised stopping line.
Their antichain property is automatic. -/

def Cross (D : ℕ) (v : BandSet) :=
  v.Nonempty ∧ ∀ i ∈ v, edge D ≤ score v + i

def First (D : ℕ) (v : BandSet) :=
  Cross D v ∧ ∀ w ⊂ v, ¬ Cross D w

def Allowed (D i : ℕ) :=
  i+101 ≤ 300*D ∧ (i+101 ≤ 200*D ∨ 200*D+100 ≤ i)

def gap (K : ℕ) := 3*K + 300

def Far (K : ℕ) (v : BandSet) :=
  ∀ i ∈ v, ∀ j ∈ v, i < j → i + gap K ≤ j

theorem bad_index (h : ¬ Cross D v) (m : v.Nonempty) :
    ∃ i ∈ v, score v + i < edge D := by
  by_contra! e
  exact h ⟨m,e⟩

theorem score_erase (m : i ∈ v) : score (v.erase i) + i = score v :=
  sum_erase_add _ _ m

theorem uncrossed (D : ℕ) (v : BandSet) (u : ∀ w ⊆ v, ¬ Cross D w) :
    (edge D:ℝ) ≤ (2:ℝ)^v.card * ((edge D:ℝ) - score v) := by
  induction v using Finset.strongInductionOn with
  | _ v ih =>
    rcases v.eq_empty_or_nonempty with rfl|e
    · simp [score]
    obtain ⟨i,m,h⟩ := bad_index (u v Subset.rfl) e
    have q := ih (v.erase i) (erase_ssubset m) (fun w l => u w (l.trans (erase_subset _ _)))
    have a : (score (v.erase i):ℝ) + i = score v := by exact_mod_cast score_erase m
    have b : (score v:ℝ) + i < edge D := by exact_mod_cast h
    have z : ((edge D:ℝ) - score (v.erase i)) ≤ 2*((edge D:ℝ) - score v) := by linarith
    refine q.trans ((mul_le_mul_of_nonneg_left z (by positivity)).trans_eq ?_)
    rw [←mul_assoc,←pow_succ,card_erase_add_one m]

theorem choose_first (u : ∃ w ⊆ v, Cross D w) : ∃ w ⊆ v, First D w := by
  let G := v.powerset.filter (Cross D)
  obtain ⟨w,m,h⟩ := u
  obtain ⟨s,t,b⟩ := exists_min_image G card ⟨w,mem_filter.mpr ⟨mem_powerset.mpr m,h⟩⟩
  obtain ⟨l,g⟩ := mem_filter.mp t
  have y := mem_powerset.mp l
  exact ⟨s,y,g,fun z e q => (card_lt_card e).not_ge
    (b z (mem_filter.mpr ⟨mem_powerset.mpr (e.1.trans y),q⟩))⟩

theorem cross_length (h : Cross D v) (e : ∀ i ∈ v, Allowed D i) : 2 ≤ v.card := by
  by_contra! t
  have v0 := card_pos.mpr h.1
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show v.card = 1 by omega)
  have f := (e i (mem_singleton_self _)).1
  have g := h.2 i (mem_singleton_self _)
  rw [edge,score,sum_singleton] at g
  omega

theorem first_residual (h : First D v) (u : 2 ≤ v.card) (l : v.card ≤ K)
    (e : Far K v) : score v + 3*v.card + 100 ≤ 600*D := by
  let i := v.min' h.1.1
  have m : i ∈ v := min'_mem _ _
  have y : (v.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem m]; omega)
  obtain ⟨j,r,g⟩ := bad_index (h.2 _ (erase_ssubset m)) y
  obtain ⟨f,t⟩ := mem_erase.mp r
  have x := e i m j t (lt_of_le_of_ne (min'_le _ _ t) f.symm)
  rw [gap] at x
  rw [edge] at g
  have s := score_erase m
  omega

theorem score_pair (h : i ≠ j) : score {i,j} = i+j := by simp [score,h]

theorem cross_small (h : Cross D v) (u : 2 ≤ v.card) : 400*D + 100 ≤ score v := by
  obtain ⟨i,m,j,r,e⟩ := Finset.one_lt_card.mp u
  have t : ({i,j}:BandSet) ⊆ v := insert_subset m (singleton_subset_iff.mpr r)
  have z : i+j ≤ score v := (score_pair e).ge.trans (sum_le_sum_of_subset t)
  have a := h.2 i m
  have b := h.2 j r
  unfold edge at *
  omega

theorem first_lone (h : First D v) (o : ∀ i ∈ v, Allowed D i) (u : 3 ≤ v.card)
    (m : i ∈ v) (g : 200*D < i) (r : j ∈ v) : j ≤ i := by
  by_contra! t
  have a := (o i m).2
  have d : ({i,j}:BandSet) ⊂ v := by
    refine ⟨insert_subset m (singleton_subset_iff.mpr r),fun s => ?_⟩
    have z := card_le_card s
    rw [card_pair t.ne] at z
    omega
  apply h.2 _ d
  refine ⟨⟨i,mem_insert_self _ _⟩,fun k e => ?_⟩
  rw [score_pair t.ne,edge]
  simp only [mem_insert,mem_singleton] at e
  omega

end
end Erdos1189.Dense.GridMass
