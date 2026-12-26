import Erdos1189.LmBudget
import Erdos1189.FaAnswers

/-! A class mod d is contained in the marked class mod e precisely
when e divides d and the residues agree mod e. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset Grid Fixed
open scoped Classical
noncomputable section

def Clear (D : Mask) (a : Grid.Choice) : Prop :=
  ∀ d ∈ D, ∀ e ∈ D, e < d → e ∣ d → ¬ a d ≡ a e [MOD e]

def placements (D : Mask) := (allMarks D).filter (Clear D)

variable {D A : Mask} {d X : ℕ} {a : Grid.Choice} {r : ℕ}

theorem extend_mem (ord : ∀ i ∈ D, i < d) (h : a ∈ placements D)
    (m : r ∈ free D a d) :
    Function.update a d r ∈ placements (insert d D) := by
  obtain ⟨ha,c⟩ := mem_filter.mp h
  obtain ⟨b,w⟩ := mem_filter.mp m
  have g : Regular (insert d D) (Function.update a d r) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | m
    · simpa only [Function.update_self] using mem_range.mp b
    rw [Function.update_of_ne (ord i m).ne]
    exact regular_marks ha i m
  have z : narrow (insert d D) (Function.update a d r) = Function.update a d r := by
    apply Fm.narrow_self
    intro i o
    obtain ⟨ne,u⟩ := not_or.mp (mt mem_insert.mpr o)
    rw [Function.update_of_ne ne]
    exact Fm.cube_zero ha u
  have a1 := narrow_marks g
  rw [z] at a1
  refine mem_filter.mpr ⟨a1,?_⟩
  intro i hi j hj lt dv
  rcases mem_insert.mp hi with rfl | t
  · rcases mem_insert.mp hj with e | s
    · exact (lt.ne e).elim
    rw [Function.update_self,Function.update_of_ne lt.ne]
    exact w j s lt dv
  have y := ord i t
  have o := lt.trans y
  have u := (mem_insert.mp hj).resolve_left o.ne
  rw [Function.update_of_ne y.ne,Function.update_of_ne o.ne]
  exact c i t j u lt dv

theorem grow (ord : ∀ i ∈ D, i < d) :
    (∑ a ∈ placements D, (free D a d).card) ≤ (placements (insert d D)).card := by
  have out : d ∉ D := fun h => (ord d h).false
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun p : Σ _ : Grid.Choice, ℕ =>
    Function.update p.1 d p.2)
  · rintro ⟨a,r⟩ h
    obtain ⟨m,u⟩ := mem_sigma.mp h
    exact extend_mem ord m u
  rintro ⟨a,r⟩ h ⟨b,t⟩ g eq
  change Function.update a d r = Function.update b d t at eq
  have ha := (mem_filter.mp (mem_sigma.mp h).1).1
  have hb := (mem_filter.mp (mem_sigma.mp g).1).1
  have f : a = b := by
    funext j
    by_cases v : j = d
    · subst j
      exact (Fm.cube_zero ha out).trans (Fm.cube_zero hb out).symm
    simpa [Function.update_of_ne v] using congrFun eq j
  have e : r = t := by simpa using congrFun eq d
  rw [f,e]

theorem product_bound (v : IsIrreducibleCoveringSet A) (s : ∀ d ∈ A, d ≤ X)
    (t : D ⊆ A) :
    (∏ d ∈ D, d) ≤ 2^(∑ d ∈ D, bill X d) * (placements D).card := by
  induction D using Finset.induction_on_max with
  | empty =>
    have g : narrow ∅ (fun _ => 0) ∈ placements ∅ :=
      mem_filter.mpr ⟨narrow_marks (by simp [Regular]),by simp [Clear]⟩
    rw [prod_empty,sum_empty,pow_zero,one_mul]
    exact card_pos.mpr ⟨_,g⟩
  | insert d D ord ih =>
    have h := t (mem_insert_self ..)
    have w := (subset_insert d D).trans t
    have out : d ∉ D := fun m => (ord d m).false
    have b : d * (placements D).card ≤ 2^(bill X d) * (placements (insert d D)).card := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ (grow ord))
      rw [mul_comm d,← smul_eq_mul,← sum_const,Finset.mul_sum]
      exact sum_le_sum fun a _ => one_budget (Nat.zero_lt_one.trans (v.1.1 d h))
        (s d h) (fun _ y => v.1.1 _ (w y)) (prior_gap v h w a)
    rw [prod_insert out,sum_insert out,pow_add]
    refine (Nat.mul_le_mul_left d (ih w)).trans ?_
    rw [mul_left_comm d,mul_comm (2^bill X d),mul_assoc]
    exact Nat.mul_le_mul_left _ b

end
end Erdos1189.Sieved.Meter.Spare
