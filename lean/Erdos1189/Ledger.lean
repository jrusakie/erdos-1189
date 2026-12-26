import Erdos1189.RowTax
import Erdos1189.Tiny
/-! Project the unordered alphabet estimate onto the deterministic area. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Real
variable {k n i m r p : ℕ} {u a b d : ℝ}
variable {f : ℕ → ℕ} {H S T : Finset ℕ}

def menus (k r : ℕ) (f : ℕ → ℕ) (H : Finset ℕ) (a : ℝ) (i : ℕ) :=
  (poolRows k r f H a i).powersetCard (fee (visits f i))
def terminal (k : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  (bases k f n).powersetCard (k - bill (visits f) n)
def charges (k : ℕ) (f : ℕ → ℕ) (H : Finset ℕ) (a b : ℝ) (i : ℕ) (R : Finset ℕ) :=
  ∑ x ∈ R, rowTax k f H a b i x
def Covered (k r : ℕ) (f : ℕ → ℕ) (H : Finset ℕ) (a b : ℝ) (n : ℕ) (u : ℝ) :=
  Uses (menus k r f H a) (terminal k f n) n (charges k f H a b) u
def rowBudget (k : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  weight (visits f i) * amount k f i - logFac (fee (visits f i))
def ledger (k : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  twice k n (weight ∘ visits f) (worth ∘ visits f)/2 -
    paidOrder (visits f) n + k * (2/log k)

theorem row_upper (k : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    rowBudget k f i ≤ weight (visits f i) * stock (visits f) i +
      weight (visits f i) * worth (visits f i)/2 -
      penalty (visits f i) + weight (visits f i)*(2/log k) := by
  unfold rowBudget amount penalty entry
  linarith only [(factorial_cost (fee (visits f i))).1]

theorem Route.ledger_upper (h : Route k f n) (l : 0 < log k) :
    (∑ i ∈ range n, rowBudget k f i) + ((k - bill (visits f) n:ℕ):ℝ)*stock (visits f) n
    ≤ ledger k f n := by
  have t := sum_le_sum (s:=range n) (fun i _ => row_upper k f i)
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,←sum_div,←sum_mul] at t
  have e : ∑ i ∈ range n, weight (visits f i) = (bill (visits f) n : ℝ) :=
    income_weight (visits f) n
  rw [e] at t
  have u := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.2 : (bill (visits f) n:ℝ) ≤ k)
    (show 0 ≤ 2/log k by positivity)
  rw [Nat.cast_sub h.2,ledger,twice,baseline,income_weight,paidOrder]
  simp only [Function.comp_apply, show ∀ j, income j (worth ∘ visits f) = stock (visits f) j from fun _ => rfl]
  linarith only [t,u]

theorem Route.for_header (h : Route k f n) (l : 0 < log k) (v : 0 ≤ a)
    (z : ExtraBudget k r b) {V : Shelf} (q : ∀ A ∈ V, Covered k r f H a b n u A) :
    (V.card:ℝ) ≤ exp (ledger k f n + u) := by
  have t : ∀ i < n, ∑ R ∈ menus k r f H a i, exp (-(charges k f H a b i R)) ≤
      exp (rowBudget k f i) :=
    fun i m => discounted _ _ (h.row_charge m l v z H) _
  exact (count_letters (terminal_choices h.bases_size _) t q).trans
    (exp_le_exp.mpr (add_le_add (h.ledger_upper l) le_rfl))

end
end Erdos1189.Refined
