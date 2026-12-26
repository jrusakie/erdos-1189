import Erdos1189.BinValue
/-! Weighted visits for binary subdivision. -/
namespace Erdos1189.Transport.Split
open Finset Grid Direct Tiling
variable {A B C D G M R U T S H V Y J K : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

def chargeTree (w : Mask → ℕ) (k : ℕ) : ℕ → Mask → Mask → ℕ
  | 0,_,_ => 0
  | n+1,R,D =>
    w D + match Grid.Stream.query k D with
      | none => 0
      | some G =>
        if G.card = k then 0
        else ∑ B ∈ zones k G R D, chargeTree w k n B.1 B.2

theorem zones_disjoint (k : ℕ) (G R D : Mask) :
    Set.PairwiseDisjoint (↑(zones k G R D) : Set Rect) (fun B : Rect => band B.1 B.2) := by
  intro B b C c n
  apply disjoint_left.mpr
  intro A z q
  exact n (carve_disjoint b c (mem_band.mp z).1 (mem_band.mp z).2
    (mem_band.mp q).1 (mem_band.mp q).2)

theorem zone_sum (v : R ⊆ D) (l : Leads G D) (w : Mask → ℕ) (k : ℕ) :
    w D + ∑ B ∈ zones k G R D, ∑ V ∈ band B.1 B.2, w V ≤
      ∑ V ∈ band R D, w V := by
  let Z := (zones k G R D).biUnion fun B => band B.1 B.2
  have s : Z ⊆ (band R D).erase D := by
    intro A a
    obtain ⟨B,b,i⟩ := mem_biUnion.mp a
    obtain ⟨r,t⟩ := mem_band.mp i
    exact mem_erase.mpr ⟨fun e => (zone_tight l b).2 (e ▸ t),
      mem_band.mpr ⟨(carve_sound b).2.1.trans r,t.trans (zone_inside b)⟩⟩
  have n : D ∉ Z := fun t => (mem_erase.mp (s t)).1 rfl
  have h : insert D Z ⊆ band R D := insert_subset
    (mem_band.mpr ⟨v,Subset.rfl⟩) (s.trans (erase_subset _ _))
  rw [←sum_biUnion (zones_disjoint k G R D),← sum_insert n]
  exact sum_le_sum_of_subset h

theorem chargeTree_le (w : Mask → ℕ) (v : ∀ i ∈ D, 1 < i) (s : R ⊆ D) (k n : ℕ) :
    chargeTree w k n R D ≤ ∑ A ∈ band R D, w A := by
  induction n generalizing D R with
  | zero => simp [chargeTree]
  | succ n ih =>
    have u : w D ≤ ∑ A ∈ band R D, w A :=
      single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_band.mpr ⟨s,Subset.rfl⟩)
    rw [chargeTree]
    split
    · exact u
    next G z =>
      rw [Grid.Stream.query_eq] at z
      split
      · exact u
      · apply le_trans _ (zone_sum s (sub_leads (ask_info v z).1.1) w k)
        apply Nat.add_le_add_left
        exact sum_le_sum fun B b => ih (fun _ m => v _ (zone_inside b m)) (carve_sound b).1.1

theorem total_nodes (v : ∀ i ∈ D, 1 < i) (s : R ⊆ D) (k n : ℕ) :
    chargeTree (fun _ => 1) k n R D ≤ 2^D.card := by
  have u := chargeTree_le (fun _ => 1) v s k n
  rw [sum_const,smul_eq_mul,mul_one] at u
  exact u.trans ((card_filter_le _ _).trans (card_powerset _).le)

theorem no_repeat (U : Mask) (v : ∀ i ∈ D, 1 < i) (s : R ⊆ D) (k n : ℕ) :
    chargeTree (fun A => if A = U then 1 else 0) k n R D ≤ 1 := by
  refine (chargeTree_le _ v s k n).trans ?_
  simp only [sum_ite_eq']
  split <;> simp

def fees (k x : ℕ) :=
  chargeTree (Grid.Stream.meter k) k ((pool x).card+1) ∅ (pool x)

def effort (k : ℕ) := Grid.Stream.visited fees readBox k k (k+1)

open Filter

theorem savings :
    ∃ b : ℕ, 0 < b ∧ ∀ D : ℕ, ∀ᶠ k : ℕ in atTop,
      (effort k * D^k)^b * (Nat.log 2 k)^k ≤ k.factorial^b :=
  Grid.Stream.log_saving effort (Grid.Stream.any_amount fees readBox eq_minimax
    (fun k x => chargeTree_le (Grid.Stream.meter k) (pool_labels x)
      (empty_subset _) k ((pool x).card+1)))

end Erdos1189.Transport.Split
