import Erdos1189.GapDimension
namespace Erdos1189.RankGap
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open scoped Classical
variable {F G : List Col} {E : List Mask} {f : Mask → Col} {Q : Mask → Prop}

/-! A rank computation with isolated surviving columns. Only their
number contributes, even when each has many separating evaluations. -/

variable [CharZero K]

theorem survives (h : dual K L F U k f S) (s : ∀ T ∈ E, T ∈ U.powersetCard k)
    (n : S ∉ E) : accepts (E.map f ++ F) (f S) = false := by
  obtain ⟨l,g,y,d⟩ := h
  have t : space K ↥(range L) (E.map f ++ F) ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨C,m,rfl⟩
    apply LinearMap.mem_ker.mpr
    rcases List.mem_append.mp m with a|a
    · obtain ⟨T,j,rfl⟩ := List.mem_map.mp a
      exact d _ (s _ j) (fun e => n (e ▸ j))
    exact g _ a
  rw [←Bool.not_eq_true,accepts_iff K ↥(range L)]
  exact fun a => y (LinearMap.mem_ker.mp (t a))

theorem consumed (h : parse K Z C ∈ space K Z F) (G : List Col) :
    accepts (G ++ F) C = true := by
  rw [accepts_iff K Z]
  have v : space K Z F ≤ space K Z (G ++ F) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨B,m,rfl⟩
    exact space_mem K Z (List.mem_append.mpr (Or.inr m))
  exact v h

theorem jump [DecidablePred Q]
    (a : ∀ S ∈ U.powersetCard k, ¬ Q S → parse K ↥(range L) (f S) ∈ space K _ F)
    (b : ∀ S ∈ U.powersetCard k, Q S → dual K L F U k f S)
    (d : E.Nodup) (s : ∀ T ∈ E, T ∈ U.powersetCard k) :
    gain F (E.map f) = (E.toFinset.filter Q).card := by
  induction E with
  | nil => simp [gain]
  | cons S E ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    have m := s _ List.mem_cons_self
    have y : ∀ T ∈ E, T ∈ U.powersetCard k := fun T e => s _ (List.mem_cons_of_mem _ e)
    rw [List.map_cons,gain,ih d y,List.toFinset_cons,filter_insert]
    by_cases q : Q S
    · have h : S ∉ E.toFinset.filter Q := by simp [n]
      rw [survives (b _ m q) y n,ite_eq_right Bool.false_ne_true,ite_eq_left q,
        card_insert_of_notMem h,add_comm]
    rw [consumed (a _ m q) (E.map f),ite_eq_left rfl,zero_add,ite_eq_right q]

theorem total [DecidablePred Q]
    (a : ∀ S ∈ U.powersetCard k, ¬ Q S → parse K ↥(range L) (f S) ∈ space K _ F)
    (b : ∀ S ∈ U.powersetCard k, Q S → dual K L F U k f S)
    (v : ∀ i ∈ U, 1 < i) (l : ∀ i ∈ U, i ≤ m+2) :
    gain F ((names U k m).map f) = ((U.powersetCard k).filter Q).card := by
  have g : (names U k m).toFinset = U.powersetCard k := names_spec v l
  exact (jump a b (names_distinct U k m) (fun T z => g ▸ List.mem_toFinset.mpr z)).trans
    (by rw [g])

end Erdos1189.RankGap
