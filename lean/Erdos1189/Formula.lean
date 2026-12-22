import Erdos1189.Columns

/-!
# The coefficient formula

The input k and cutoff x determine every column before any coefficient
is taken. There is no iteration over sets of k moduli in this expression.
-/

noncomputable section
open Finset
namespace Erdos1189

def allColumns (N : ℕ) : Columns where
  I := ↥((range N).powerset)
  index := inferInstance
  coeff T := (-1) ^ T.val.card
  weight T m := spare T.val m

def masked (N : ℕ) (D : Finset ℕ) : Columns where
  I := ↥D × ↥((range N).powerset)
  index := inferInstance
  coeff i := (-1) ^ i.2.val.card
  weight i m := if i.1.val = m then 1 else spare i.2.val m

def oneLess (N : ℕ) (D : Finset ℕ) (k : ℕ) :=
  (masked N D).sub ((Columns.const (D.card - k : ℕ)).times (allColumns N))

def height (k x : ℕ) := (k + 1) * x ^ k

def indicator (N k x : ℕ) : Columns :=
  ((oneLess N (Icc 2 x) k).vanish (height k x)).sub
    ((allColumns N).vanish (height k x))

def formula (k x : ℕ) : ℕ :=
  (((indicator x.factorial k x).extract (Icc 2 x) k) / (height k x).factorial).toNat

theorem all_value (N : ℕ) (M : Finset ℕ) :
    (allColumns N).value M = sieve N M := by
  unfold Columns.value sieve
  exact sum_coe_sort (range N).powerset
    (fun T => (-1 : ℤ) ^ T.card * ∏ m ∈ M, (spare T m : ℤ))

theorem erase_product (T M : Finset ℕ) (d : ℕ) :
    (∏ m ∈ M, (if d = m then (1 : ℤ) else spare T m)) =
      ∏ m ∈ M.erase d, (spare T m : ℤ) := by
  by_cases hd : d ∈ M
  · rw [← mul_prod_erase M (fun m => if d = m then (1 : ℤ) else spare T m) hd,
      ite_eq_left rfl, one_mul]
    exact prod_congr rfl fun _ hm => ite_eq_right (mem_erase.mp hm).1.symm
  · rw [erase_eq_of_notMem hd]
    exact prod_congr rfl fun _ hm => ite_eq_right (ne_of_mem_of_not_mem hm hd).symm

theorem masked_value (N : ℕ) (D M : Finset ℕ) :
    (masked N D).value M = ∑ d ∈ D, sieve N (M.erase d) := by
  change (∑ i : ↥D × ↥((range N).powerset), (-1 : ℤ) ^ i.2.val.card *
    ∏ m ∈ M, if i.1.val = m then (1 : ℤ) else spare i.2.val m) = _
  rw [Fintype.sum_prod_type]
  simp only [erase_product]
  rw [← sum_coe_sort D (fun d => sieve N (M.erase d))]
  apply sum_congr rfl
  intro d _
  exact sum_coe_sort (range N).powerset
    (fun T => (-1 : ℤ) ^ T.card * ∏ m ∈ M.erase d.val, (spare T m : ℤ))

theorem oneLess_value (N : ℕ) {D M : Finset ℕ} {k : ℕ}
    (hs : M ⊆ D) (hc : M.card = k) :
    (oneLess N D k).value M = deletion N M := by
  rw [oneLess, Columns.value_sub, Columns.value_times, Columns.value_const,
    masked_value, all_value]
  have he : (∑ d ∈ D \ M, sieve N (M.erase d)) = ↑(D.card - k : ℕ) * sieve N M := by
    calc
      _ = ∑ _d ∈ D \ M, sieve N M :=
        sum_congr rfl fun _ hd => by rw [erase_eq_of_notMem (mem_sdiff.mp hd).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hs, hc]
  rw [← he, sub_eq_iff_eq_add', deletion, sum_sdiff hs]

end Erdos1189
