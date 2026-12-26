import Erdos1189.OrbitRead
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! The whole multiaffine distribution is now available without
listing the surviving masks. A new restriction costs one contraction. -/

def box (k x : ℕ) :=
  let u := sites k x
  subtotal u (program u) k (Profile.core k x)

theorem weighted (d : u.Nodup) (v : legal u) (j : ℕ) (f : ℕ → ℕ → ℚ) :
    sumAt u j (program u) f =
      ∑ S ∈ (u.toFinset.powersetCard j).filter IsIrreducibleCoveringSet,
        ∏ i ∈ u.toFinset, f i (bits S i) := by
  rw [at_degree d,sum_filter]
  apply sum_congr rfl
  intro S m
  rw [reads d v (mem_powersetCard.mp m).1]
  split <;> simp

theorem number (d : u.Nodup) (v : legal u) (j : ℕ) (D : Mask) :
    subtotal u (program u) j D =
    (((u.toFinset.powersetCard j).filter IsIrreducibleCoveringSet).filter (· ⊆ D)).card := by
  rw [Indicator.subtotal,weighted d v,←sum_boole]
  exact sum_congr rfl fun _ m => restricted (mem_powersetCard.mp (mem_filter.mp m).1).1 _

theorem positive (d : u.Nodup) (v : legal u) (j : ℕ) (D : Mask) :
    0 < subtotal u (program u) j D ↔
      ∃ S ⊆ D, S ⊆ u.toFinset ∧ IsIrreducibleCoveringSet S ∧ S.card = j := by
  rw [number d v,Nat.cast_pos,card_pos]
  simp only [Finset.Nonempty,mem_filter,mem_powersetCard]
  exact exists_congr fun _ =>
    ⟨fun h => ⟨h.2,h.1.1.1,h.1.2,h.1.1.2⟩,fun h => ⟨⟨⟨h.2.1,h.2.2.2⟩,h.2.2.1⟩,h.1⟩⟩

theorem full (d : u.Nodup) (v : legal u) (j : ℕ) :
    subtotal u (program u) j u.toFinset =
    ((u.toFinset.powersetCard j).filter IsIrreducibleCoveringSet).card := by
  rw [number d v,filter_eq_self.mpr]
  exact fun _ m => (mem_powersetCard.mp (mem_filter.mp m).1).1

theorem volume (k x : ℕ) : box k x = (RankGap.boxSet k x).card := by
  obtain ⟨d,v,_⟩ := site_ok k x
  simpa only [sites,sort_toFinset,box,RankGap.boxSet] using full d v k

theorem at_height (k x : ℕ) : box k x = RankGap.mass k x := by
  rw [volume,RankGap.measured]

theorem present : 0 < box k x ↔ ∃ n ∈ largestModulus k, n ≤ x := by
  rw [volume,Nat.cast_pos,card_pos]
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨i,c,b⟩ := RankGap.mem_boxSet.mp h
    have e := isGreatest_max' S i.1.nonempty
    exact ⟨_,⟨S,i,c,e⟩,b _ e.1⟩
  rintro ⟨_,⟨S,i,c,e⟩,b⟩
  exact ⟨S,RankGap.mem_boxSet.mpr ⟨i,c,fun _ z => (e.2 z).trans b⟩⟩

theorem zero : box k x = 0 ↔ ∀ i ∈ largestModulus k, x < i := by
  have v : 0 ≤ box k x := by rw [volume]; positivity
  rw [le_antisymm_iff, and_iff_left v,←not_lt,present]
  simp only [not_exists,not_and,not_le]

end
end Erdos1189.Orbit
