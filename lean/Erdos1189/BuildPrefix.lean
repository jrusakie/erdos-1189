import Erdos1189.Allowance
/-! Construction and exact accounting on each prefix of the greedy order. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Erdos1189BBMST
open Count1189 (Path Many fresh_count finiteCounts)
variable {p t s k n j i : ℕ} {a b d : ℝ}
variable {P : ℕ} {x y : ℝ} {M : Finset ℕ}

def gain (k n : ℕ) :=
  ∑ i ∈ range n, (weight (greedy k i) * stock (greedy k) i - entry (greedy k i))

def allowance (k n : ℕ) :=
  (n:ℝ) * (1 + Real.log k) + (bill (greedy k) n : ℝ) * (2/k) +
    buffer k (stock (greedy k) n)

def proceeds (k n : ℕ) := gain k n - allowance k n

theorem proceeds_step (k i : ℕ) :
    proceeds k (i+1) = proceeds k i +
      (weight (greedy k i) * stock (greedy k) i - entry (greedy k i) -
        debit k (greedy k i) (stock (greedy k) i)) := by
  unfold proceeds gain allowance debit
  rw [Finset.sum_range_succ,step_stock,step_bill]
  simp only [Nat.cast_add,Nat.cast_one,weight]
  ring

theorem divisors_step (v : P ≠ 0) (h : p.Prime) (e : P.factorization p = t) :
    Real.log ((P*p).divisors.card:ℝ) = Real.log (P.divisors.card:ℝ) + tauTerm t ∧
    Real.log (P.divisors.card:ℝ) =
      Real.log ((t:ℝ)+1) + Real.log ((newRows P p).card:ℝ) := by
  have b : P.divisors.card = (t+1) * (newRows P p).card := by
    simpa only [e,newRows] using (fresh_count v h).1
  have d : (P*p).divisors.card = (t+2) * (newRows P p).card := by
    simpa only [e,newRows] using (fresh_count v h).2
  have pos : 0 < (newRows P p).card := by
    have q : 0 < P.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v⟩⟩
    rw [b] at q
    exact Nat.pos_of_mul_pos_left q
  rw [b,d,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    tauTerm,Real.log_div (by positivity) (by positivity)]
  exact ⟨by ring,rfl⟩

theorem build_prefix (h : 0 < k) (v : 1 ≤ Real.log k) (t : n ≤ span k) :
    ∃ P : ℕ, 0 < P ∧ Tracks P (greedy k) n ∧
      Real.log (P.divisors.card:ℝ) = stock (greedy k) n ∧
      Many P (bill (greedy k) n) (proceeds k n) := by
  induction n with
  | zero =>
    have d : proceeds k 0 = 0 := by
      have l : 0 ≤ 4 * Real.log k := by linarith
      simp [proceeds,gain,allowance,bill,buffer,stock,min_eq_left l]
    refine ⟨1,by decide,?_,?_,?_⟩
    · simp [Tracks,portfolio]
    · simp [stock]
    · rw [d]
      simpa [bill] using Count1189.binary 0
  | succ i ih =>
    have l := Nat.le_of_succ_le t
    obtain ⟨P,p,r,y,z⟩ := ih l
    have g := greedy_prime h l
    have a := novel h l r
    obtain ⟨u,b⟩ := divisors_step p.ne' g a
    refine ⟨_,Nat.mul_pos p g.pos,track_step p.ne' r g a,?_,?_⟩
    · rw [u,y,step_stock]
      rfl
    rw [step_bill,proceeds_step]
    apply append_at p.ne' z g
    have w := supply_old p.ne' g (tracked_before h l r)
    have s := charge_choose (stock (greedy k) i) h v (greedy_mem (l.trans_lt (span_lt h)))
      (ratio_from h l) w (y.symm.trans b)
    exact (Real.exp_le_exp.mpr s).trans_eq (Real.exp_log
      (Nat.cast_pos.mpr (Nat.choose_pos w)))

end
end Erdos1189.Refined
