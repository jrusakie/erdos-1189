import Erdos1189.ChargeRows
/-! All two-coordinate appearances of the same original row use the same pair.
Consequently one list suffices for all heavy coordinates. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}
variable {d b h c k : ℕ} {a : I → J → ℕ} {i : I} {x : J → ℕ}
variable {L : List J} {P Q X : ℕ → Finset I} {n l : ℕ}

theorem live_mono (e : n ≤ l) : live S (U \ seen L l) i ⊆ live S (U \ seen L n) i := by
  intro j u
  obtain ⟨m,b⟩ := mem_inter.mp u
  obtain ⟨g,f⟩ := mem_sdiff.mp m
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨g,fun x => f (seen_mono e x)⟩,b⟩

def pairAt (S : I → Finset J) (U : Finset J) (L : List J) (i : I) :=
  if f : ∃ n, (live S (U \ seen L n) i).card = 2 then
    live S (U \ seen L f.choose) i else ∅

theorem pairAt_le (S : I → Finset J) (U : Finset J) (L : List J) (i : I) :
    (pairAt S U L i).card ≤ 2 := by
  unfold pairAt
  split
  next h => exact h.choose_spec.le
  · simp

theorem live_pair (q : (live S (U \ seen L n) i).card = 2) :
    pairAt S U L i = live S (U \ seen L n) i := by
  unfold pairAt
  split
  next h =>
    rcases le_total n h.choose with e|e
    · exact eq_of_subset_of_card_le (live_mono e) (q.le.trans h.choose_spec.ge)
    · exact (eq_of_subset_of_card_le (live_mono e) (h.choose_spec.le.trans q.ge)).symm
  next f => exact (f ⟨n,q⟩).elim

def heavySet (S : I → Finset J) (U : Finset J) (L : List J) (A : Finset I) (h : ℕ) :=
  U.filter fun j => h < (uses (pairAt S U L) A j).card

theorem heavy_mem (m : j ∈ U) (t : B ⊆ A) (f : heavy (live S (U \ seen L n)) B h j) :
    j ∈ heavySet S U L A h := by
  refine mem_filter.mpr ⟨m,lt_of_lt_of_le f (card_le_card ?_)⟩
  intro i e
  obtain ⟨p,s⟩ := mem_filter.mp e
  obtain ⟨i',q⟩ := mem_filter.mp p
  exact mem_filter.mpr ⟨t i',by rwa [live_pair s]⟩

theorem heavy_total (S : I → Finset J) (U : Finset J) (L : List J) (A : Finset I) (h : ℕ) :
    (heavySet S U L A h).card * (h+1) ≤ 2*A.card := by
  let V := heavySet S U L A h
  have z : V.card * (h+1) ≤ ∑ j ∈ V, (uses (pairAt S U L) A j).card := by
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun _ m => (mem_filter.mp m).2
  have e : ∑ j ∈ V, (uses (pairAt S U L) A j).card =
      ∑ i ∈ A, (V ∩ pairAt S U L i).card := by
    simp only [uses,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [←card_filter,filter_mem_eq_inter]
  rw [e] at z
  apply z.trans
  rw [mul_comm,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => (card_le_card inter_subset_right).trans (pairAt_le _ _ _ _)

end
end Erdos1189.Incidence
