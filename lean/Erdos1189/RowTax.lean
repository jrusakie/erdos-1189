import Erdos1189.Blocks
/-! Three finite alphabets for a row. Intersections are priced at the
first applicable level and are harmless in the mass estimate. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Real
variable {k n i m r p : ℕ} {u a b d : ℝ}
variable {f : ℕ → ℕ} {H S T : Finset ℕ}

def suppTax (a b : ℝ) (S T : Finset ℕ) (x : ℕ) :=
  if x ∈ S then 0 else a + if x ∈ T then 0 else b

theorem suppTax_le (v : 0 ≤ a) (w : 0 ≤ b) (S T : Finset ℕ) (x : ℕ) :
    suppTax a b S T x ≤ a+b := by unfold suppTax; split_ifs <;> linarith

theorem charge_part (T U : Finset ℕ) (v : 0 ≤ a) :
    (∑ x ∈ U, if x ∈ T then a else 0) ≤ T.card * a := by
  rw [←sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) v

theorem charge_union (S T U : Finset ℕ) (v : 0 ≤ a) (b : ℝ) :
    ∑ x ∈ S ∪ T ∪ U, exp (-suppTax a b S T x) ≤
      S.card + T.card * exp (-a) + U.card * exp (-b) := by
  let V := S ∪ T ∪ U
  have t := add_le_add (add_le_add (charge_part S V zero_le_one)
    (charge_part T V (exp_pos (-a)).le)) (charge_part U V (exp_pos (-b)).le)
  rw [←sum_add_distrib,←sum_add_distrib,mul_one] at t
  refine le_trans (sum_le_sum fun x u => ?_) t
  have l := exp_pos (-a)
  have q := exp_pos (-b)
  have y : exp (-(a+b)) ≤ exp (-b) := exp_le_exp.mpr (by linarith)
  unfold suppTax
  simp only [mem_union] at u
  split_ifs <;> first | contradiction | simp only [add_zero,zero_add,neg_zero,exp_zero]; linarith | tauto

def tails (p : ℕ) (H : Finset ℕ) := insert 1 (insert p (H.image (fun q => p*q)))
def cap (k r : ℕ) := (k+1)^r + 1
def joint (S T : Finset ℕ) := (S ×ˢ T).image (fun z => z.1 * z.2)
def Eligible (k : ℕ) (H : Finset ℕ) (z : Item) (a : ℝ) :=
  ((z.2:ℝ)+1) * ((H.card:ℝ)+2) * log k ≤ exp a
def ordinary (k : ℕ) (f : ℕ → ℕ) (H : Finset ℕ) (i : ℕ) (a : ℝ) :=
  if Eligible k H (visits f i) a then joint (bases k f i) (tails (f i) H) else ∅
def extra (k r : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  joint (bases k f i) (range (cap k r))
def poolRows (k r : ℕ) (f : ℕ → ℕ) (H : Finset ℕ) (a : ℝ) (i : ℕ) :=
  plain k f i ∪ ordinary k f H i a ∪ extra k r f i
def rowTax (k : ℕ) (f : ℕ → ℕ) (H : Finset ℕ) (a b : ℝ) (i : ℕ) :=
  suppTax a b (plain k f i) (ordinary k f H i a)

theorem tails_size (p : ℕ) (H : Finset ℕ) : ((tails p H).card:ℝ) ≤ H.card + 2 := by
  have y : (tails p H).card ≤ H.card + 2 := by
    refine (card_insert_le _ _).trans ?_
    have q := card_insert_le p (H.image (fun q => p*q))
    have s := card_image_le (s:=H) (f:=fun q => p*q)
    omega
  exact_mod_cast y

theorem joint_size (S T : Finset ℕ) :
    ((joint S T).card : ℝ) ≤ (S.card:ℝ) * T.card := by
  rw [←Nat.cast_mul,←card_product]
  exact Nat.cast_le.mpr card_image_le

theorem joint_mem (m : i ∈ S) (l : p ∈ T) : i*p ∈ joint S T :=
  mem_image.mpr ⟨(i,p),mem_product.mpr ⟨m,l⟩,rfl⟩


theorem scale_charge {e L x y t : ℝ} (p : 0 < e) (l : 0 < L)
    (u : 0 ≤ t) (v : x ≤ t*y) (z : e*y*L ≤ exp b) :
    x*exp (-b) ≤ t/e/L := by
  rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) l,←mul_div_right_comm,
    le_div_iff₀ p]
  calc x * L * e ≤ t*y * L * e := by gcongr
       _ = t * (e*y*L) := by ring
       _ ≤ t * exp b := mul_le_mul_of_nonneg_left z u

theorem charge_exp {e L t : ℝ} (p : 0 < e) :
    exp t / e + exp t / e / L + exp t / e / L ≤
    exp (t - log e + 2/L) := by
  rw [exp_add,exp_sub,exp_log p]
  have z := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2/L)) (div_pos (exp_pos t) p).le
  exact le_trans (le_of_eq (by ring)) z


def amount (k : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  stock (visits f) i - log (((visits f i).2:ℝ)+1) + 2/log k

def ExtraBudget (k r : ℕ) (b : ℝ) :=
  ((k:ℝ)+1) * (cap k r:ℝ) * log k ≤ exp b

theorem Route.row_charge (h : Route k f n) (v : i < n) (l : 0 < log k)
    (w : 0 ≤ a) (z : ExtraBudget k r b) (H : Finset ℕ) :
    ∑ x ∈ poolRows k r f H a i, exp (-(rowTax k f H a b i x)) ≤ exp (amount k f i) := by
  let e := ((visits f i).2:ℝ)+1
  let V := stock (visits f) i
  have p : 0 < e := by unfold e; positivity
  have q := (h.prefix v.le).bases_size
  have t : ((ordinary k f H i a).card:ℝ) * exp (-a) ≤ exp V / e / log k := by
    unfold ordinary
    split
    next y =>
      exact scale_charge p l (exp_pos V).le ((joint_size _ _).trans
        (mul_le_mul q (tails_size _ _) (Nat.cast_nonneg _) (exp_pos _).le)) y
    next => rw [card_empty,Nat.cast_zero,zero_mul]; positivity
  have u : e ≤ (k:ℝ)+1 :=
    add_le_add (Nat.cast_le.mpr ((times_le _ _ _).trans (v.le.trans h.short))) le_rfl
  have x : ((extra k r f i).card:ℝ) * exp (-b) ≤ exp V / e / log k := by
    refine scale_charge p l (exp_pos V).le ?_ ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (cap k r))) l.le).trans z)
    refine (joint_size _ _).trans ?_
    rw [card_range]
    exact mul_le_mul_of_nonneg_right q (Nat.cast_nonneg _)
  exact (charge_union _ _ _ w _).trans
    ((add_le_add (add_le_add (h.plain_size v) t) x).trans (charge_exp p))

end
end Erdos1189.Refined
