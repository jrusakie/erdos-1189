import Erdos1189.Intervals
import Mathlib.Data.Finset.Pi

/-! A second, finite arithmetic decision for the dual obstruction.
For a fixed certificate, a union of integer intervals describes all
unresolved sizes at once. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A U : Mask} {d k x : ℕ} {P N : Collection} {Q R : Needs}

def fill (P : Collection) (f : ∀ C ∈ P, Mask) : ChoiceOfCuts :=
  fun C => if h : C ∈ P then f C h else ∅

def quotaList (P : Collection) (V : Mask → Mask) (F : Mask → Mask → Need) :=
  (P.pi (fun C => (V C).powerset)).image fun f => pick P (fill P f) F

theorem quotaList_mem {V : Mask → Mask} {F : Mask → Mask → Need} :
    Q ∈ quotaList P V F ↔
      ∃ f : ChoiceOfCuts, (∀ C ∈ P, f C ⊆ V C) ∧ pick P f F = Q := by
  constructor
  · intro m
    obtain ⟨f,w,rfl⟩ := mem_image.mp m
    refine ⟨fill P f,?_,rfl⟩
    intro C c
    simp only [fill,dite_eq_left c]
    exact mem_powerset.mp (mem_pi.mp w C c)
  · rintro ⟨f,t,rfl⟩
    refine mem_image.mpr ⟨(fun C _ => f C),mem_pi.mpr fun C c => mem_powerset.mpr (t C c),?_⟩
    apply image_congr
    intro C c
    change C ∈ P at c
    simp only [fill,dite_eq_left c]

theorem quotaList_bound (P : Collection) (V : Mask → Mask) (F : Mask → Mask → Need) :
    (quotaList P V F).card ≤ 2 ^ ∑ C ∈ P, (V C).card := by
  unfold quotaList
  apply card_image_le.trans
  simp only [card_pi,card_powerset,Finset.prod_pow_eq_pow_sum,le_refl]

def blues (U : Mask) (P : Collection) := quotaList P id (blue U)
def reds (U : Mask) (N : Collection) := quotaList N (fun D => U \ D) (red U)

theorem blues_iff (s : A ⊆ U) :
    ¬blockedBy P A ↔ ∃ Q ∈ blues U P, meets Q (U \ A) := by
  rw [miss_blue s]
  constructor
  · rintro ⟨f,sub,m⟩
    exact ⟨_,quotaList_mem.mpr ⟨f,sub,rfl⟩,m⟩
  · rintro ⟨Q,h,m⟩
    obtain ⟨f,t,rfl⟩ := quotaList_mem.mp h
    exact ⟨f,t,m⟩

theorem reds_iff (s : A ⊆ U) :
    ¬excludedBy N A ↔ ∃ R ∈ reds U N, meets R A := by
  rw [miss_red s]
  constructor
  · rintro ⟨f,sub,m⟩
    exact ⟨_,quotaList_mem.mpr ⟨f,sub,rfl⟩,m⟩
  · rintro ⟨R,h,m⟩
    obtain ⟨f,t,rfl⟩ := quotaList_mem.mp h
    exact ⟨f,t,m⟩

def clear (U : Mask) (P N : Collection) (k : ℕ) :=
  ∀ R ∈ reds U N, ∀ Q ∈ blues U P, ¬Bands U R Q k

instance (U P N k) : Decidable (clear U P N k) := by unfold clear; infer_instance

theorem clear_iff : clear U P N k ↔ Screen k U P N := by
  constructor
  · intro h A a
    by_contra ng
    obtain ⟨Q,m,q⟩ := (blues_iff a.1).mp a.2.2
    obtain ⟨R,n,r⟩ := (reds_iff a.1).mp ng
    exact h R n Q m (bands_iff.mpr ⟨A,a.1,a.2.1,r,q⟩)
  · intro h R n Q m b
    obtain ⟨A,s,c,r,q⟩ := bands_iff.mp b
    exact (reds_iff s).mpr ⟨R,n,r⟩ (h A ⟨s,c,(blues_iff s).mpr ⟨Q,m,q⟩⟩)

theorem balance_minimum (k x : ℕ) :
    IsLeast (largestModulus k) x ↔ x ∈ largestModulus k ∧
    ∃ P N, Positive k P ∧ Negative N ∧ clear (pool (x-1)) P N k := by
  simp only [dual_minimum,clear_iff]

end Erdos1189.Transport
