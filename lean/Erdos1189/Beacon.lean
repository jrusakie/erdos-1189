import Erdos1189.Reading
/-! A flag for a heavy digit records just the underlying prime. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Incidence
open Real
variable {N k n m i j r s B C h p : ℕ} {a b d : ℝ} {A H : Finset ℕ}
    {L : List (Place N)} {P Q Y : ℕ → Finset ℕ}
local instance (priority := high) (N : ℕ) : DecidableEq (Place N) := Classical.typeDecidableEq _

def beacons (L : List (Place N)) (A : Finset ℕ) (h : ℕ) :=
  heavySet (support N) univ L A h

def marked (L : List (Place N)) (A : Finset ℕ) (h : ℕ) :=
  (beacons L A h).image base

variable (R : Reading k r B C h A L P Q Y)
include R

theorem Reading.all_columns (x : Place N) :
    ∃ (i : ℕ) (u : i < L.length), L[i] = x := by
  have g : x ∈ seen L L.length := by rw [R.all]; exact mem_univ _
  rw [seen_end] at g
  exact List.mem_iff_getElem.mp (List.mem_toFinset.mp g)

theorem Reading.marked_mem : marked L A h ∈ flags (columns L) L.length := by
  refine mem_powerset.mpr ?_
  intro p v
  obtain ⟨x,_,rfl⟩ := mem_image.mp v
  obtain ⟨i,u,rfl⟩ := R.all_columns x
  exact mem_image.mpr ⟨i,mem_range.mpr u,columns_at u⟩

theorem Reading.density : (beacons L A h).card * (h+1) ≤ 2*k := by
  rw [←R.card]
  exact heavy_total _ _ _ _ _

theorem Reading.unseen_bound (x : Place N) : base x ≤ k+1 := by
  obtain ⟨i,u,rfl⟩ := R.all_columns x
  rw [←columns_at u]
  exact Nat.le_of_lt_succ (mem_range.mp (R.route.label u))

omit R in
theorem complete_tail (v : i < L.length)
    (u : m ∈ inside (support N) A univ (seen L (i+1))) :
    after L i m ⊆ {L[i]} := by
  intro x e
  obtain ⟨t,b⟩ := after_mem.mp e
  have l := (member_inside.mp u).2 x (mem_univ _) b
  rw [seen_add v,mem_insert] at l
  exact mem_singleton.mpr (l.resolve_right t)

theorem Reading.assigned_length (v : i < L.length) (u : m ∈ Y i) (w : 1 ≤ r) :
    (after L i m).card ≤ r := by
  rcases chosen_or_complete R.alloc v u with t|t
  · exact ((R.batch v).2.2.1 _ t).2
  · exact (card_le_card (complete_tail v t)).trans (by simpa)

theorem Reading.fallback (v : i < L.length) (u : m ∈ Y i) (w : 1 ≤ r) :
    m ∈ extra k r (columns L) i := by
  have t := (R.route.prefix v.le).bases_mem (before_sub L i m)
  have f : ∏ j ∈ after L i m, base j ∈ range (cap k r) := by
    refine mem_range.mpr (Nat.lt_succ_iff.mpr ?_)
    exact (prod_le_pow_card _ _ (k+1) fun _ _ => R.unseen_bound _).trans
      (pow_le_pow_right₀ (by omega) (R.assigned_length v u w))
  have g := joint_mem t f
  rw [R.read v.le (R.placed v u)] at g
  exact g

end
end Erdos1189.Refined
