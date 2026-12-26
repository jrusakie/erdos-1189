import Erdos1189.AllWeights
import Erdos1189.HereditaryRank
/-! An identity using only allowed patterns amounts to one row restriction. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Erdos1189.Phase Erdos1189.Row
variable {P : Finset ℕ → Prop} [DecidablePred P]


def prune (P : Finset ℕ → Prop) [DecidablePred P] (f : Index → ℚ) (b : Index) :=
  if P b.support then f b else 0

theorem read_keep (P : Finset ℕ → Prop) [DecidablePred P] (l : Pattern.Form) (C : Col) :
    l (parse ℚ Unit (keep P C)) = read (prune P (listen l)) (parse ℚ Unit C) := by
  induction C with
  | nil => simp [keep,parse]
  | cons p C ih =>
    rcases p with ⟨b,t⟩
    have e : read (prune P (listen l)) (cell b []) =
        if P b.support then l (cell b []) else 0 :=
      congrFun (read_all _) b
    change l (parse ℚ Unit (List.filter _ (_ :: _))) = _
    rw [List.filter_cons,parse,map_add,map_smul,e,←ih]
    by_cases q : P b.support <;> simp [q,parse,keep]

theorem null_iff (P : Finset ℕ → Prop) [DecidablePred P] (l : Pattern.Form) (F : List Col) :
    space ℚ Unit (F.map (keep P)) ≤ LinearMap.ker l ↔
      space ℚ Unit F ≤ LinearMap.ker (read (prune P (listen l))) := by
  constructor
  · intro h
    apply Submodule.span_le.mpr
    rintro x ⟨C,m,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [←read_keep]
    exact LinearMap.mem_ker.mp (h (space_mem ℚ Unit (List.mem_map.mpr ⟨C,m,rfl⟩)))
  intro h
  apply Submodule.span_le.mpr
  rintro x ⟨C,m,rfl⟩
  obtain ⟨B,n,rfl⟩ := List.mem_map.mp m
  apply LinearMap.mem_ker.mpr
  rw [read_keep]
  exact LinearMap.mem_ker.mp (h (space_mem ℚ Unit n))

theorem dual_part (P : Finset ℕ → Prop) [DecidablePred P] (d : u.Nodup) :
    screen P (matrix L k r u) = true ↔ P ∅ ∧
      ∃ f : Index → ℚ, f 0 = 1 ∧ Long (trim L k (prune P f)) u r := by
  rw [screen,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',←Bool.not_eq_true,
      accepts_iff ℚ Unit,parse,parse,add_zero,Rat.cast_one,one_smul,separate]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨l,e,h⟩
    have t := (flat_iff d).mp ((vanished _ d).mpr ((null_iff P _ _).mp h))
    rw [read_all] at t
    exact ⟨listen l,e,t⟩
  · rintro ⟨f,e,h⟩
    refine ⟨read f,by rwa [read_all],(null_iff P _ _).mpr ((vanished _ d).mp ?_)⟩
    rw [read_all,read_all]
    exact (flat_iff d).mpr h

theorem price_rule (P : Finset ℕ → Prop) [DecidablePred P] (d : u.Nodup) :
    screen P (matrix L k r u) = true ↔ P ∅ ∧ ∃ p, identity L k r u.toFinset (prune P p) := by
  rw [dual_part P d]
  apply and_congr_right
  intro t
  constructor
  · rintro ⟨f,e,v⟩
    refine ⟨price f,fun a h => ?_⟩
    have g := v a (fun i m => h i (List.mem_toFinset.mpr m))
    have n : price (prune P f) = prune P (price f) := by
      funext i
      by_cases y : P i.support <;> simp [y,prune,price]
    have z : prune P f 0 = 1 := by simp [prune,t,e]
    rw [sum_gap d (fun i m => (h i m).1),z,n,sub_eq_zero] at g
    exact g.symm
  · rintro ⟨p,h⟩
    obtain ⟨f,e,v⟩ := twist p
    refine ⟨f,e,fun a w => ?_⟩
    have n : ∀ i ∈ u.toFinset, 0 < a i ∧ a i ≤ r+1 :=
      fun i m => w i (List.mem_toFinset.mp m)
    have z : prune P f 0 = 1 := by simp [prune,t,e]
    rw [sum_gap d (fun i m => (n i m).1),sub_eq_zero,z,←h a n,score,score]
    apply sum_congr rfl
    intro T m
    have g := mem_groups.mp m
    have b : trace a T ≠ 0 := by
      intro q
      have y := trace_support (T:=T) (fun i h => (n i (g.2.1 h)).1)
      rw [q,Finsupp.support_zero] at y
      exact g.1 y.symm
    by_cases y : P (trace a T).support
    · simpa only [prune,ite_eq_left y,price] using (v _ b).symm
    simp [prune,price,y]

end
end Erdos1189.Pattern
