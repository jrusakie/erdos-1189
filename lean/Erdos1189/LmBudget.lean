import Erdos1189.LpCount
import Erdos1189.FmCount
import Erdos1189.Sieve

/-! No chosen residues are inputs to this budget. Readiness need
not be monotone as the threshold increases. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset Grid Fixed
open scoped Classical
noncomputable section

def debt (d u : ℕ) :=
  if ¬ Ready d (2^(u^10)) (u^24) then (u+1)^10 else 0
def bill (X d : ℕ) := 2 + ∑ u ∈ Icc 1 X, debt d u

variable {X d : ℕ} {D A : Mask} {a : Grid.Choice}

theorem prior_gap (v : IsIrreducibleCoveringSet A) (m : d ∈ A)
    (s : D ⊆ A) (a : Grid.Choice) : (free D a d).Nonempty := by
  by_contra n
  apply v.2 (A.erase d) (erase_ssubset m)
  refine ⟨fun i h => v.1.1 _ (mem_erase.mp h).2,fun e => a e,?_⟩
  intro z
  have p := Nat.zero_lt_one.trans (v.1.1 d m)
  have no : ¬ ∀ e ∈ D, e < d → e ∣ d → ¬ (rep z p).val ≡ a e [MOD e] :=
    fun h => n ⟨_,mem_filter.mpr ⟨mem_range.mpr (rep z p).isLt,h⟩⟩
  push Not at no
  obtain ⟨e,he,t,g,eq⟩ := no
  refine ⟨e,mem_erase.mpr ⟨t.ne,s he⟩,?_⟩
  have di : (e : ℤ) ∣ d := by exact_mod_cast g
  exact ((rep_modEq z p).symm.of_dvd di).trans (Int.natCast_modEq_iff.mpr eq)

theorem one_budget (m : 0 < d) (x : d ≤ X) (v : ∀ e ∈ D, 1 < e)
    (g : (free D a d).Nonempty) :
    d ≤ 2^(bill X d) * (free D a d).card := by
  have step (u : ℕ) (p : 0 < u) (l : u ≤ X+1) :
      d ≤ 2^(bill X d) * (free D a d).card ∨ 1+u^10 ≤ bill X d := by
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases z : u = 0
      · right
        simp [z,bill]
      rcases ih (by omega) (by omega) with done | h
      · exact .inl done
      by_cases ok : Ready d (2^(u^10)) (u^24)
      · left
        refine (free_count m v ok g).trans (Nat.mul_le_mul_right _ ?_)
        rw [←pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · right
        have j := single_le_sum (f:=debt d) (fun _ _ => Nat.zero_le _)
          (show u ∈ Icc 1 X from mem_Icc.mpr ⟨by omega,by omega⟩)
        rw [debt,ite_eq_left ok] at j
        unfold bill
        omega
  rcases step (X+1) (by omega) le_rfl with done | h
  · exact done
  have c := Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) (X+1)
  exact (le_trans (show d ≤ bill X d by omega) Nat.lt_two_pow_self.le).trans
    (Nat.le_mul_of_pos_right _ (card_pos.mpr g))

end
end Erdos1189.Sieved.Meter.Spare
