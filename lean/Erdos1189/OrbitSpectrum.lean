import Erdos1189.OrbitPoint
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Change the degree or the height after producing the program.
Membership of the maximum spectrum is detected by strict jumps. -/

theorem smaller (d : u.Nodup) (v : legal u) (t : j ≤ k) (y : x ≤ n)
    (c : Profile.core k n ⊆ u.toFinset) :
    limit u (program u) j x = box j x := by
  rw [limit,number d v,volume]
  congr 2
  ext S
  rw [mem_filter,mem_filter,mem_powersetCard,RankGap.mem_boxSet]
  constructor
  · exact fun h => ⟨h.1.2,h.1.1.2,fun i m => Nat.le_of_lt_succ (mem_range.mp (h.2 m))⟩
  rintro ⟨b,e,g⟩
  exact ⟨⟨⟨(Profile.kept b (e.le.trans t) (fun i z => (g i z).trans y)).trans c,e⟩,b⟩,
    fun _ m => mem_range.mpr (Nat.lt_succ_of_le (g _ m))⟩

theorem jump (k x : ℕ) : box k x < box k (x+1) ↔ x+1 ∈ largestModulus k := by
  have s : RankGap.boxSet k x ⊆ RankGap.boxSet k (x+1) := by
    intro S h
    obtain ⟨i,c,u⟩ := RankGap.mem_boxSet.mp h
    exact RankGap.mem_boxSet.mpr ⟨i,c,fun a z => (u a z).trans (Nat.le_succ _)⟩
  rw [volume,volume,Nat.cast_lt]
  constructor
  · intro l
    have p : RankGap.boxSet k x ⊂ RankGap.boxSet k (x+1) :=
      ⟨s,fun v => l.not_ge (card_le_card v)⟩
    obtain ⟨S,h,b⟩ := (ssubset_iff_of_subset s).mp p
    obtain ⟨i,c,u⟩ := RankGap.mem_boxSet.mp h
    have f : x+1 ∈ S := by
      by_contra v
      exact b (RankGap.mem_boxSet.mpr ⟨i,c,fun _ z => Nat.lt_succ_iff.mp
        ((u _ z).lt_of_ne (fun e => v (e ▸ z)))⟩)
    exact ⟨S,i,c,f,fun _ z => u _ z⟩
  rintro ⟨S,i,c,f⟩
  apply card_lt_card
  refine ⟨s,fun t => ?_⟩
  have b := t (RankGap.mem_boxSet.mpr ⟨i,c,fun _ z => f.2 z⟩)
  exact (Nat.not_succ_le_self x) ((RankGap.mem_boxSet.mp b).2.2 _ f.1)

theorem all (k : ℕ) : box k (3 * 2^(k-3)) = irreducibleCount k := by
  have e : (RankGap.boxSet k (3 * 2^(k-3)) : Set Mask) =
      {S | IsIrreducibleCoveringSet S ∧ S.card = k} := by
    ext S
    refine RankGap.mem_boxSet.trans ?_
    constructor
    · exact fun h => ⟨h.1,h.2.1⟩
    rintro ⟨i,c⟩
    have h := (admissible_size k).mp ⟨S,i,c⟩
    have t := isGreatest_max' S i.1.nonempty
    have a := (sharp_maximum k h).2 (show S.max' _ ∈ largestModulus k from ⟨S,i,c,t⟩)
    exact ⟨i,c,fun _ z => (t.2 z).trans a⟩
  rw [volume,←Set.ncard_coe_finset,e]
  rfl

theorem local_all (d : u.Nodup) (v : legal u) (t : j ≤ k)
    (y : 3 * 2^(j-3) ≤ n) (c : Profile.core k n ⊆ u.toFinset) :
    limit u (program u) j (3 * 2^(j-3)) = irreducibleCount j :=
  (smaller d v t y c).trans (all j)

end
end Erdos1189.Orbit
