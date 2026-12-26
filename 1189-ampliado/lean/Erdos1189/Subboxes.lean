import Erdos1189.GreedyTile
/-! An interval may carry required labels as well as a ceiling.
Only the partition uses the requirements. -/
namespace Erdos1189.Transport.Tiling
open Finset Grid Direct
variable {A B C D G M R U T S H V Y J K : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

def valid (k : ℕ) (R D : Mask) := R ⊆ D ∧ R.card ≤ k ∧ k ≤ D.card
instance (k : ℕ) (R D : Mask) : Decidable (valid k R D) := by
  unfold valid
  infer_instance

def parts (k : ℕ) (G R D : Mask) :=
  (traces G D).filter (fun B => valid k (R ∪ B) (ceiling G D B))

theorem part_size (m : B ∈ parts k G R D) :
    valid k (R ∪ B) (ceiling G D B) := (mem_filter.mp m).2

theorem part_sub (m : B ∈ parts k G R D) :
    ceiling G D B ⊆ D := (tile_inside (mem_filter.mp m).1).2.1

theorem part_tight (l : Leads G D) (m : B ∈ parts k G R D) :
    ceiling G D B ⊂ D := by
  exact ⟨part_sub m,fun t => (tile_inside (mem_filter.mp m).1).2.2 (l.trans (sub_leads t))⟩

theorem part_unique (m : B ∈ parts k G R D) (u : R ∪ B ⊆ A) (s : A ⊆ ceiling G D B)
    (n : C ∈ parts k G R D) (w : R ∪ C ⊆ A) (t : A ⊆ ceiling G D C) :
    B = C := (tile_one (mem_filter.mp m).1 (subset_union_right.trans u) s).unique
      (tile_one (mem_filter.mp n).1 (subset_union_right.trans w) t)

theorem part_choose (c : A.card = k) (t : R ⊆ A) (s : A ⊆ D) (f : ¬Leads G A) :
    ∃ B ∈ parts k G R D, R ∪ B ⊆ A ∧ A ⊆ ceiling G D B := by
  obtain ⟨B,⟨b,i,z⟩,_⟩ := (tile_partition s).mp f
  have v := union_subset t i
  exact ⟨B,mem_filter.mpr ⟨b,v.trans z,(card_le_card v).trans c.le,c.ge.trans (card_le_card z)⟩,v,z⟩

def band (R D : Mask) := D.powerset.filter (fun A => R ⊆ A)

theorem mem_band : A ∈ band R D ↔ R ⊆ A ∧ A ⊆ D := by
  simp [band,and_comm]

theorem part_disjoint (k : ℕ) (G R D : Mask) :
    Set.PairwiseDisjoint ↑(parts k G R D) (fun B => band (R ∪ B) (ceiling G D B)) := by
  intro B b C c n
  apply disjoint_left.mpr
  intro A z q
  exact n (part_unique b (mem_band.mp z).1 (mem_band.mp z).2 c
    (mem_band.mp q).1 (mem_band.mp q).2)

theorem part_volume (v : R ⊆ D) (l : Leads G D) (k : ℕ) :
    1 + ∑ B ∈ parts k G R D, (band (R ∪ B) (ceiling G D B)).card ≤ (band R D).card := by
  let Z := (parts k G R D).biUnion fun B => band (R ∪ B) (ceiling G D B)
  have s : Z ⊆ (band R D).erase D := by
    intro A a
    obtain ⟨B,b,i⟩ := mem_biUnion.mp a
    obtain ⟨r,t⟩ := mem_band.mp i
    exact mem_erase.mpr ⟨fun e => (part_tight l b).2 (e ▸ t),
      mem_band.mpr ⟨subset_union_left.trans r,t.trans (part_sub b)⟩⟩
  have h := card_le_card s
  rw [card_erase_of_mem (mem_band.mpr ⟨v,Subset.rfl⟩)] at h
  have y := card_pos.mpr (show (band R D).Nonempty from ⟨D,mem_band.mpr ⟨v,Subset.rfl⟩⟩)
  rw [←card_biUnion (part_disjoint k G R D)]
  exact Nat.add_le_of_le_sub' y h

end Erdos1189.Transport.Tiling
