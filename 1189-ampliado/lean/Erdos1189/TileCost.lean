import Erdos1189.TileSurvey
import Erdos1189.ScalarSize
/-! An amortized bound for any nonnegative integer charge per visit.
Charging only one pool certifies that memoization is unnecessary. -/
namespace Erdos1189.Transport.Tiling
open Finset Grid Direct
variable {A B C D G M R U T S H V Y J K : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

def toll (w : Mask → ℕ) (k : ℕ) : ℕ → Mask → Mask → ℕ
  | 0,_,_ => 0
  | n+1,R,D =>
    w D + match ask k D with
      | none => 0
      | some G =>
        if G.card = k then 0
        else ∑ B ∈ parts k G R D, toll w k n (R ∪ B) (ceiling G D B)

theorem part_sum (v : R ⊆ D) (l : Leads G D) (w : Mask → ℕ) (k : ℕ) :
    w D + ∑ B ∈ parts k G R D, ∑ V ∈ band (R ∪ B) (ceiling G D B), w V ≤
      ∑ V ∈ band R D, w V := by
  let Z := (parts k G R D).biUnion fun B => band (R ∪ B) (ceiling G D B)
  have s : Z ⊆ (band R D).erase D := by
    intro A a
    obtain ⟨B,b,i⟩ := mem_biUnion.mp a
    obtain ⟨r,t⟩ := mem_band.mp i
    exact mem_erase.mpr ⟨fun e => (part_tight l b).2 (e ▸ t),
      mem_band.mpr ⟨subset_union_left.trans r,t.trans (part_sub b)⟩⟩
  have n : D ∉ Z := fun t => (mem_erase.mp (s t)).1 rfl
  have h : insert D Z ⊆ band R D := insert_subset
    (mem_band.mpr ⟨v,Subset.rfl⟩) (s.trans (erase_subset _ _))
  rw [←sum_biUnion (part_disjoint k G R D),← sum_insert n]
  exact sum_le_sum_of_subset h

theorem toll_le (w : Mask → ℕ) (v : ∀ i ∈ D, 1 < i) (s : R ⊆ D) (k n : ℕ) :
    toll w k n R D ≤ ∑ A ∈ band R D, w A := by
  induction n generalizing D R with
  | zero => simp [toll]
  | succ n ih =>
    have u : w D ≤ ∑ A ∈ band R D, w A :=
      single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_band.mpr ⟨s,Subset.rfl⟩)
    rw [toll]
    split
    · exact u
    next G z =>
      split
      · exact u
      · apply le_trans _ (part_sum s (sub_leads (ask_info v z).1.1) w k)
        apply Nat.add_le_add_left
        exact sum_le_sum fun B b => ih (fun _ m => v _ (part_sub b m)) (part_size b).1

theorem visits (v : ∀ i ∈ D, 1 < i) (s : R ⊆ D) (k n : ℕ) :
    toll (fun _ => 1) k n R D ≤ 2^D.card := by
  have u := toll_le (fun _ => 1) v s k n
  rw [sum_const,smul_eq_mul,mul_one] at u
  exact u.trans ((card_filter_le _ _).trans (card_powerset _).le)

theorem unique_visit (U : Mask) (v : ∀ i ∈ D, 1 < i) (s : R ⊆ D) (k n : ℕ) :
    toll (fun A => if A = U then 1 else 0) k n R D ≤ 1 := by
  refine (toll_le _ v s k n).trans ?_
  simp only [sum_ite_eq']
  split <;> simp

end Erdos1189.Transport.Tiling
