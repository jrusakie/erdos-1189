import Erdos1189.Learn

/-! A pair of independently checkable certificates. No reference to
an optimal value, an input catalogue or a previous call in the checker. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D U S T : Mask} {k x : ℕ} {P F : Collection}

def genuine (k x : ℕ) (A : Mask) : Prop :=
  A.card = k ∧ (∀ d ∈ A, d ≤ x) ∧ Wins k A ∧ ∀ d ∈ A, ¬Wins k (A.erase d)
instance (k x A) : Decidable (genuine k x A) := by unfold genuine; infer_instance

theorem genuine_iff :
    genuine k x A ↔ IsIrreducibleCoveringSet A ∧ A.card = k ∧ ∀ d ∈ A, d ≤ x := by
  constructor
  · rintro ⟨c,u,w,t⟩
    refine ⟨irreducible_iff_deletions.mpr ⟨(wins_iff.mp w).1,fun d m h => ?_⟩,c,u⟩
    exact t d m (wins_iff.mpr ⟨h,(card_le_card (erase_subset _ _)).trans c.le⟩)
  · rintro ⟨ir,c,u⟩
    exact ⟨c,u,wins_iff.mpr ⟨ir.1,c.le⟩,fun d m t =>
      (irreducible_iff_deletions.mp ir).2 _ m (wins_iff.mp t).1⟩

def approves (k x : ℕ) (P : Collection) : Prop :=
  (∀ C ∈ P, Wins k C ∧ C.card < k) ∧ blank k (pool x) P
instance (k x P) : Decidable (approves k x P) := by unfold approves; infer_instance

theorem approves_no (a : approves k x P) :
    ¬∃ z ∈ largestModulus k, z ≤ x := by
  rintro ⟨z,⟨B,ir,c,g⟩,l⟩
  have p : Positive k P := fun C m => ⟨(wins_iff.mp (a.1 C m).1).1,(a.1 C m).2⟩
  exact blank_sound (pool_good (U:=pool x) (x:=x) (filter_subset _ _)) p a.2
    (pool_mem ir fun d m => (g.2 m).trans l) ir c

def result (k x : ℕ) := report k x (pool x)
theorem result_ok (k x : ℕ) :
    (match (result k x).found with
    | some A => genuine k x A
    | none => approves k x (result k x).learned) ∧
    (result k x).tests ≤ ((result k x).learned.card+1) *
      2 ^ (∑ C ∈ (result k x).learned, C.card)^2 := by
  have good (F : Collection) (r : Represents k x F) :
      (result k x).learned ⊆ short k F ∧
      TrueAnswer k x (pool x) (result k x).learned (result k x).found ∧
      (result k x).tests ≤ ((result k x).learned.card+1) *
        2 ^ (∑ C ∈ (result k x).learned, C.card)^2 :=
    report_ok (U:=pool x) (filter_subset _ _) r
  obtain ⟨s,h,q⟩ := good _ (at_top k x)
  refine ⟨?_,q⟩
  have p := short_ok (at_top k x) s
  cases e : (result k x).found with
  | none =>
    rw [e] at h
    exact ⟨fun C m => ⟨wins_iff.mpr ⟨(p C m).1,(p C m).2.le⟩,(p C m).2⟩,h⟩
  | some A =>
    rw [e] at h
    exact genuine_iff.mpr h

theorem learnHit_iff : (result k x).found.isSome = true ↔ ∃ z ∈ largestModulus k, z ≤ x := by
  have h := (result_ok k x).1
  cases e : (result k x).found with
  | none =>
    rw [e] at h
    exact iff_of_false (by decide) (approves_no h)
  | some A =>
    rw [e] at h
    obtain ⟨ir,c,u⟩ := genuine_iff.mp h
    have g := isGreatest_max' A ir.1.nonempty
    exact iff_of_true rfl ⟨_,⟨A,ir,c,g⟩,u _ g.1⟩

def acceptPair (k x : ℕ) (A : Mask) (P : Collection) :=
  decide (genuine k x A ∧ approves k (x-1) P)

theorem accept_iff : IsLeast (largestModulus k) x ↔ ∃ A P, acceptPair k x A P = true := by
  rw [bracket,← Bool.eq_iff_iff.mpr (learnHit_iff.trans existsAt_iff.symm :
      (result k x).found.isSome = true ↔ existsAt k x = true),
      ← Bool.eq_iff_iff.mpr (learnHit_iff.trans existsAt_iff.symm :
      (result k (x-1)).found.isSome = true ↔ existsAt k (x-1) = true)]
  constructor
  · rintro ⟨m,n⟩
    have h := (result_ok k x).1
    have l := (result_ok k (x-1)).1
    cases e : (result k x).found with
    | none => simp [e] at m
    | some A =>
      rw [e] at h
      cases w : (result k (x-1)).found with
      | some => simp [w] at n
      | none =>
        rw [w] at l
        exact ⟨A,_,decide_eq_true ⟨h,l⟩⟩
  · rintro ⟨A,P,c⟩
    obtain ⟨a,p⟩ := of_decide_eq_true c
    obtain ⟨ir,t,u⟩ := genuine_iff.mp a
    have g := isGreatest_max' A ir.1.nonempty
    exact ⟨learnHit_iff.mpr ⟨_,⟨A,ir,t,g⟩,u _ g.1⟩,
      Bool.eq_false_iff.mpr fun h => approves_no p (learnHit_iff.mp h)⟩

end Erdos1189.Transport
