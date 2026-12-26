import Erdos1189.Arithmetic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A finite packing argument for finding divisors in a prescribed range.
No asymptotics for primes or smooth numbers are required. -/
namespace Erdos1189.Grid
open Finset

def rough (f z : ℕ) := (range z).filter (fun a => a.Coprime f)
def stack (f n t : ℕ) := (rough f (n/t*f)).image (fun a => t*a)
def shelves (f n u : ℕ) := (Icc 1 u).biUnion (stack f n)

theorem rough_blocks {f : ℕ} (hf : 0 < f) (n : ℕ) :
    (rough f (n*f)).card = (rough f f).card*n := by
  rw [← card_range n, ← card_product, card_range]
  refine card_bij' (fun a _ => (a%f,a/f)) (fun b _ => b.1+f*b.2) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨le,co⟩ := mem_filter.mp ha
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hf),?_⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hf).mpr (mem_range.mp le))⟩
    rwa [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec,Nat.gcd_comm,
      ← Nat.coprime_iff_gcd_eq_one]
  · rintro ⟨r,q⟩ h
    obtain ⟨hr,hq⟩ := mem_product.mp h
    obtain ⟨lt,co⟩ := mem_filter.mp hr
    have rr := mem_range.mp lt
    have qq := mem_range.mp hq
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hf).mp ?_),?_⟩
    · simpa [Nat.add_mul_div_left _ _ hf,Nat.div_eq_of_lt rr] using qq
    · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt rr] using co
  · exact fun a _ => Nat.mod_add_div a f
  · rintro ⟨r,q⟩ h
    have hr : r < f := mem_range.mp (mem_filter.mp (mem_product.mp h).1).1
    simp [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hf,
      Nat.mod_eq_of_lt hr,Nat.div_eq_of_lt hr]

theorem stack_gcd {f n t d : ℕ} (div : t ∣ f) (h : d ∈ stack f n t) : d.gcd f = t := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  rw [(mem_filter.mp hr).2.gcd_mul_right_cancel,Nat.gcd_eq_left div]

theorem shelves_size {u R n : ℕ} (hu : u ≤ R) (hn : R.factorial ∣ n) :
    ((shelves R.factorial n u).card : ℝ) =
      ((rough R.factorial R.factorial).card : ℝ) * n * (harmonic u : ℝ) := by
  let f := R.factorial
  have div (t) (ht : t ∈ Icc 1 u) : t ∣ f :=
    Nat.dvd_factorial (mem_Icc.mp ht).1 ((mem_Icc.mp ht).2.trans hu)
  have pd : (↑(Icc 1 u) : Set ℕ).PairwiseDisjoint (stack f n) := by
    intro t ht b hb neq
    exact disjoint_left.mpr fun _ h e => neq
      ((stack_gcd (div t ht) h).symm.trans (stack_gcd (div b hb) e))
  rw [shelves,card_biUnion pd,Nat.cast_sum,harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have tp : 0 < t := (mem_Icc.mp ht).1
  have inj : Function.Injective (fun a => t*a) := fun _ _ e => Nat.eq_of_mul_eq_mul_left tp e
  have hd : n/t*t = n := Nat.div_mul_cancel ((div _ ht).trans hn)
  have eq : ((n/t : ℕ) : ℝ) = (n:ℝ) * (t:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff (by positivity)]
    exact_mod_cast hd
  rw [stack,card_image_of_injective _ inj,rough_blocks (Nat.factorial_pos _),
    Nat.cast_mul,eq,Rat.cast_inv,Rat.cast_natCast,mul_assoc]


theorem shelves_sub {R n u : ℕ} (hu : u ≤ R) (hn : R.factorial ∣ n) :
    shelves R.factorial n u ⊆ range (n*R.factorial) := by
  intro d hd
  obtain ⟨t,ht,hr⟩ := mem_biUnion.mp hd
  obtain ⟨r,h,rfl⟩ := mem_image.mp hr
  obtain ⟨tp,tu⟩ := mem_Icc.mp ht
  have td := (Nat.dvd_factorial tp (tu.trans hu)).trans hn
  have := Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp h).1) tp
  rwa [← mul_assoc,Nat.mul_div_cancel' td,← mem_range] at this

def hasDiv (b y d : ℕ) : Prop := ∃ t ∈ Icc y b, t ∣ d

instance (b y d : ℕ) : Decidable (hasDiv b y d) := by
  unfold hasDiv
  infer_instance

theorem bad_mem {R n y b d : ℕ} (hy : 0 < y) (yr : y ≤ R) (hr : y*R ≤ b)
    (hn : R.factorial ∣ n) (le : d < n*R.factorial) (no : ¬hasDiv b y d) :
    d ∈ shelves R.factorial n y := by
  let S := (Icc 1 b).filter (· ∣ d)
  have by1 : 1 ≤ b := (Nat.mul_pos hy (hy.trans_le yr)).trans_le hr
  have ne : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by1⟩,one_dvd _⟩⟩
  let t := S.max' ne
  obtain ⟨ht,dv⟩ := mem_filter.mp (max'_mem S ne)
  have tp : 0 < t := (mem_Icc.mp ht).1
  have ty : t < y := lt_of_not_ge fun h => no ⟨t,mem_Icc.mpr ⟨h,(mem_Icc.mp ht).2⟩,dv⟩
  obtain ⟨r,dr⟩ := dv
  have co : r.Coprime R.factorial := by
    by_cases rr : r = 1
    · simp [rr]
    rw [Nat.coprime_factorial_iff rr]
    by_contra! h
    have dvm : t*r.minFac ∣ t*r := mul_dvd_mul_left t (Nat.minFac_dvd r)
    have hi := (Nat.mul_le_mul ty.le h).trans hr
    have lo : t < t*r.minFac := lt_mul_of_one_lt_right tp (Nat.minFac_prime rr).one_lt
    exact (not_le_of_gt lo) (le_max' S _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨tp.trans lo,hi⟩,dr.symm ▸ dvm⟩))
  have td : t ∣ n := (Nat.dvd_factorial tp (ty.le.trans yr)).trans hn
  have lr : r < n/t*R.factorial := by
    apply Nat.lt_of_mul_lt_mul_left (a:=t)
    rwa [← mul_assoc,Nat.mul_div_cancel' td,← dr]
  exact mem_biUnion.mpr ⟨t,mem_Icc.mpr ⟨tp,ty.le⟩,mem_image.mpr
    ⟨r,mem_filter.mpr ⟨mem_range.mpr lr,co⟩,dr.symm⟩⟩


theorem harmonic_compare {y A : ℕ} (hy : 0 < y) (lg : 1 ≤ Real.log (y : ℝ)) :
    (A:ℝ) * (harmonic y : ℝ) ≤ 2 * (harmonic (y^A) : ℝ) := by
  have h := Real.log_le_log (show (0:ℝ) < ((y^A : ℕ) : ℝ) by positivity)
    (show (((y^A : ℕ)) : ℝ) ≤ ((y^A+1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ _)
  have he := h.trans (log_add_one_le_harmonic (y^A))
  rw [Nat.cast_pow,Real.log_pow] at he
  exact (mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log y).trans
    (by linarith : 1 + Real.log y ≤ 2 * Real.log (y : ℝ))) (Nat.cast_nonneg A)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left he (by norm_num))

theorem few_bad {u : Mask} {x y A b : ℕ} (sub : u ⊆ Icc 1 x)
    (hy : 0 < y) (lg : 1 ≤ Real.log (y : ℝ)) (a : 0 < A)
    (hr : y * y^A ≤ b) (hx : (y^A).factorial^2 ≤ x) :
    A*(u.filter (fun d => ¬hasDiv b y d)).card ≤ 4*x := by
  let R := y^A
  let f := R.factorial
  let n := (x/(f*f)+1)*f
  have fp : 0 < f := Nat.factorial_pos R
  have yr : y ≤ R := Nat.le_self_pow a.ne' _
  have hn : f ∣ n := dvd_mul_left _ _
  have up : n*f ≤ x + f*f := by
    unfold n
    rw [mul_assoc,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have gt : x < n*f := by
    unfold n
    rw [mul_assoc,← Nat.div_lt_iff_lt_mul (by positivity : 0 < f*f)]
    exact Nat.lt_succ_self _
  have hb : (u.filter (fun d => ¬hasDiv b y d)) ⊆ shelves f n y := by
    intro d hd
    exact bad_mem hy yr hr hn (((mem_Icc.mp (sub (mem_filter.mp hd).1)).2).trans_lt gt)
      (mem_filter.mp hd).2
  have by2 : A*(shelves f n y).card ≤ 2*(shelves f n R).card := by
    have hl := harmonic_compare (A:=A) hy lg
    have step : (A:ℝ)*((shelves f n y).card:ℝ) ≤ (2:ℝ)*((shelves f n R).card:ℝ) := by
      rw [shelves_size yr hn,shelves_size (le_refl R) hn,mul_left_comm,mul_left_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    exact_mod_cast step
  have c := card_le_card (shelves_sub (le_refl R) hn)
  rw [card_range] at c
  change (shelves f n R).card ≤ n*f at c
  have sm : f*f ≤ x := by rw [← sq]; exact hx
  exact (Nat.mul_le_mul_left A (card_le_card hb)).trans (by2.trans (by omega))

end Erdos1189.Grid
