import Erdos1189.Harvest

/-! A pointwise decision with certificate size controlled by two
intrinsic antichains. They enter only in the proof, never the input. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B D U : Mask} {d e k x : ℕ} {P N F : Collection}

def decideBox (k x : ℕ) (U : Mask) :=
  harvest k x U (2^x + 2^U.card + 1) ∅ ∅

theorem decideBox_ok (h : U ⊆ Icc 2 x) (r : Represents k x F) :
    Certified k x U (decideBox k x U).2 ∧
      (decideBox k x U).1 ≤ (short k F).card + (edges k U).card + 1 := by
  have bound : short k F ⊆ (Icc 2 x).powerset := by
    intro A m
    obtain ⟨w,_,v⟩ := r.trim.1 _ (mem_filter.mp m).1
    exact mem_powerset.mpr (fun d hd => mem_Icc.mpr ⟨w.1 _ hd,v _ hd⟩)
  have size := card_le_card bound
  rw [card_powerset,Nat.card_Icc] at size
  have m : (short k F).card ≤ 2^x := size.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have sub : edges k U ⊆ U.powerset :=
    fun _ e => mem_powerset.mpr (edge_mem.mp e).1
  have v := card_le_card sub
  rw [card_powerset] at v
  have big : leftToFind k U F ∅ ∅ < 2^x + 2^U.card + 1 := by
    simp only [leftToFind,sdiff_empty]
    omega
  simpa only [decideBox,leftToFind,sdiff_empty] using harvest_ok h r (empty_subset _) (empty_subset _) big

def wideHit (k x : ℕ) : Bool :=
  match (decideBox k x (pool x)).2 with
  | .found _ => true
  | _ => false

theorem wideHit_iff :
    wideHit k x = true ↔ ∃ z ∈ largestModulus k, z ≤ x := by
  have h := (decideBox_ok (U:=pool x) (filter_subset _ _) (at_top k x)).1
  unfold wideHit
  cases e : (decideBox k x (pool x)).2 with
  | dry => rw [e] at h; exact False.elim h
  | found B =>
    rw [e] at h
    obtain ⟨ir,c,b⟩ := h
    have g := isGreatest_max' B ir.1.nonempty
    exact ⟨fun _ => ⟨_,⟨B,ir,c,g⟩,b _ g.1⟩,fun _ => rfl⟩
  | closed P N =>
    rw [e] at h
    obtain ⟨p,n,s⟩ := h
    constructor
    · simp
    · rintro ⟨z,⟨A,i,c,g⟩,l⟩
      exact False.elim (quiet_sound p n s i c (pool_mem i (fun _ m => (g.2 m).trans l)))

theorem wide_eq (k x : ℕ) : wideHit k x = existsAt k x :=
  Bool.eq_iff_iff.mpr (wideHit_iff.trans existsAt_iff.symm)

theorem wide_bracket : IsLeast (largestModulus k) x ↔
    wideHit k x = true ∧ wideHit k (x-1) = false := by
  rw [wide_eq,wide_eq,bracket]

theorem wide_minimum (k x : ℕ) :
    IsLeast (largestModulus k) x ↔ x ∈ largestModulus k ∧
      ∃ P N, Positive k P ∧ Quiet k N ∧ balanced (pool (x-1)) P N k := by
  have v (a) (ha : a ∈ pool (x-1)) : 1 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
  simp only [balanced_iff]
  rw [dual_minimum,←quiet_exact v,screen_exact v]

end Erdos1189.Transport
