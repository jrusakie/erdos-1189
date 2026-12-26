import Erdos1189.BuildPrefix
/-! Appending binary layers leaves the number of choices for
the next binary layer unchanged. This allows padding to every size. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Erdos1189BBMST
open Count1189 (Path Many fresh_count finiteCounts)
variable {p t s k n j i : ℕ} {a b d : ℝ}
variable {P : ℕ} {x y : ℝ} {M : Finset ℕ}
theorem same_binary (v : P ≠ 0) : (newRows (P*2) 2).card = (newRows P 2).card := by
  have t := (fresh_count v Nat.prime_two).2
  have s := (fresh_count (mul_ne_zero v (by decide : (2:ℕ) ≠ 0)) Nat.prime_two).1
  rw [Nat.factorization_mul v (by decide : (2:ℕ) ≠ 0),Finsupp.add_apply,
    Nat.prime_two.factorization,Finsupp.single_eq_same] at s
  exact Nat.eq_of_mul_eq_mul_left (show 0 < P.factorization 2+2 by omega) (s.symm.trans t)

theorem padded (p : 0 < P) (h : Many P n x) (t : 2 ≤ (newRows P 2).card)
    (b : Real.exp y ≤ (newRows P 2).card) (j : ℕ) :
    Real.exp (x + (j:ℝ)*y) ≤ (irreducibleCount (n+j+2) : ℝ) := by
  induction j generalizing P n x with
  | zero => simpa using finish_binary p h t
  | succ j ih =>
    have e : Real.exp y ≤ (((newRows P 2).card.choose (2-1)):ℝ) := by simpa
    have m := append_at p.ne' h Nat.prime_two e
    have g := ih (P:=P*2) (by omega) m (by rwa [same_binary p.ne'])
      (by rwa [same_binary p.ne'])
    rw [show n+(2-1)+j+2 = n+(j+1)+2 by omega] at g
    rw [Nat.cast_add,Nat.cast_one,show x+((j:ℝ)+1)*y = x+y+j*y by ring]
    exact g

theorem exp_le_k {f : Stream} (g : Tracks P f n)
    (v : ∀ i < n, f i ∈ tags k) (p : ℕ) : P.factorization p ≤ k := by
  by_contra! e
  obtain ⟨i,u,q⟩ := mem_image.mp ((g p k).mpr e)
  have := (mem_tags.mp (v i (mem_range.mp u))).2.2
  rw [q] at this
  exact (lt_irrefl _ this)

theorem many_to_count (p : 0 < P) (t : P.factorization 2 ≤ k)
    (r : Real.log (P.divisors.card:ℝ) = y) (m : Many P n x) (z : n+2 ≤ k)
    (e : Real.log 2 + Real.log ((k:ℝ)+1) ≤ y) :
    x + ((k:ℝ)-n-2) * (y - Real.log ((k:ℝ)+1)) ≤ Real.log (irreducibleCount k : ℝ) := by
  let a := (newRows P 2).card
  have q : P.divisors.card = (P.factorization 2+1)*a := (fresh_count p.ne' Nat.prime_two).1
  have u : 0 < P.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,p.ne'⟩⟩
  have b : Real.exp (y - Real.log ((k:ℝ)+1)) ≤ (a:ℝ) := by
    rw [←r,Real.exp_sub,Real.exp_log (Nat.cast_pos.mpr u),Real.exp_log (by positivity),
      div_le_iff₀ (by positivity),q,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm (a:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (add_le_add (by exact_mod_cast t) le_rfl) (by positivity)
  have s : 2 ≤ a := by
    have l := Real.exp_le_exp.mpr (le_sub_iff_add_le.mpr e)
    rw [Real.exp_log (by norm_num)] at l
    exact_mod_cast l.trans b
  have d := padded p m s b (k-n-2)
  rw [show n+(k-n-2)+2 = k by omega,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_ofNat] at d
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le d)).mpr d

end
end Erdos1189.Refined
