import Erdos1189.FmData

/-! A specification by block cardinalities, used only in the proof
that each counter records the exact remaining allowance. -/
namespace Erdos1189.Fixed.Fm
open Finset Grid
open scoped Classical
noncomputable section

def spent (k : ℕ) (D : Mask) (c : Piece → ℕ) (a : Grid.Choice) (i : Piece) :=
  ((block k D i).filter fun d => a d % i.1 ≠ c i).card

def Valid (k : ℕ) (D : Mask) (c b : Piece → ℕ) (a : Grid.Choice) : Prop :=
  Regular D a ∧ ∀ i, spent k D c a i ≤ b i

variable {k d : ℕ} {D : Mask} {c b : Piece → ℕ} {a f : Grid.Choice}

theorem spent_insert (h : d ∉ D) (i : Piece) :
    spent k (insert d D) c a i = cost k c d (a d) i + spent k D c a i := by
  have nh : d ∉ D.filter (fun y => tag k y = i ∧ a y % i.1 ≠ c i) :=
    fun m => h (mem_filter.mp m).1
  simp only [spent,block,filter_filter,cost]
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem nh,add_comm]
  · rw [zero_add]

theorem valid_insert (h : d ∉ D) :
    Valid k (insert d D) c b a ↔
      a d ∈ available k c b d ∧ Valid k D c (rest k c b d (a d)) a := by
  constructor
  · rintro ⟨reg,bound⟩
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (reg d (mem_insert_self ..)),?_⟩,
      (fun x hx => reg x (mem_insert_of_mem hx)),?_⟩
    · have l := bound (tag k d)
      rw [spent_insert h] at l
      omega
    intro i
    have l := bound i
    rw [spent_insert h] at l
    unfold rest
    omega
  rintro ⟨m,reg,bound⟩
  obtain ⟨low,fee⟩ := mem_filter.mp m
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl | l
    · exact mem_range.mp low
    exact reg _ l
  intro i
  have le : cost k c d (a d) i ≤ b i := by
    by_cases e : tag k d = i
    · exact e ▸ fee
    simp [cost,e]
  have z := bound i
  unfold rest at z
  rw [spent_insert h]
  omega

theorem Valid.transfer (v : Valid k D c b a) (same : ∀ d ∈ D, f d = a d) :
    Valid k D c b f := by
  refine ⟨fun d hd => by rw [same d hd]; exact v.1 d hd,fun i => ?_⟩
  refine le_trans ?_ (v.2 i)
  apply card_le_card
  intro d hd
  obtain ⟨m,r⟩ := mem_filter.mp hd
  rw [same d (mem_filter.mp m).1] at r
  exact mem_filter.mpr ⟨m,r⟩

end
end Erdos1189.Fixed.Fm
