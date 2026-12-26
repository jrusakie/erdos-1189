import Erdos1189.Dichotomy
import Erdos1189.Maximum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Prod

/-! Interpretation over the integers and one finite saving in the concentrated case. -/
namespace Erdos1189.Grid
open Finset

def cuts (b : ℕ) : Finset Cut :=
  (Icc 2 b).biUnion fun p => (range p).image fun r => (p,r)

theorem cuts_mem {b p r : ℕ} (h : 2 ≤ p) (e : p ≤ b) (t : r < p) :
    (p,r) ∈ cuts b :=
  mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨h,e⟩,mem_image.mpr ⟨r, mem_range.mpr t,rfl⟩⟩

theorem single_letter {D : Finset Cut} {b p d a z : ℕ}
    (h : 2 ≤ p) (e : p ≤ b) (dv : p ∣ d)
    (ha : charge (cuts b) D d a = 0) (hz : charge (cuts b) D d z = 0) :
    a % p = z % p := by
  let j := (p,a%p)
  have hj : j ∈ cuts b := cuts_mem h e (Nat.mod_lt _ (by omega))
  by_contra ne
  have hn : ∃ t ∈ cuts b, t.1 ∣ d ∧ decide (a % t.1 = t.2) = dir D t ∨
      t.1 ∣ d ∧ decide (z % t.1 = t.2) = dir D t := by
    refine ⟨j,hj,?_⟩
    cases hh : dir D j with
    | false => exact Or.inr ⟨dv,decide_eq_false (Ne.symm ne)⟩
    | true => exact Or.inl ⟨dv,decide_eq_true rfl⟩
  obtain ⟨t,ht,ht'|ht'⟩ := hn
  · have H : ∃ i ∈ cuts b, i.1 ∣ d ∧ decide (a % i.1 = i.2) = dir D i := ⟨t,ht,ht'⟩
    simp [charge,H] at ha
  · have H : ∃ i ∈ cuts b, i.1 ∣ d ∧ decide (z % i.1 = i.2) = dir D i := ⟨t,ht,ht'⟩
    simp [charge,H] at hz

theorem unpaid_bound (D : Finset Cut) {b p d : ℕ} (h : 2 ≤ p) (e : p ≤ b) (dv : p ∣ d) :
    ((range d).filter fun a => charge (cuts b) D d a = 0).card ≤ d / p := by
  conv_rhs => rw [← card_range (d/p)]
  apply card_le_card_of_injOn (fun a => a / p)
  · intro a ha
    have la := mem_range.mp (mem_filter.mp ha).1
    rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul (by omega : 0 < p),Nat.div_mul_cancel dv]
    exact la
  · intro a ha z hz eq
    have he := single_letter h e dv (mem_filter.mp ha).2 (mem_filter.mp hz).2
    have g := Nat.mod_add_div a p
    change a / p = z / p at eq
    rw [he,eq,Nat.mod_add_div] at g
    exact g.symm

theorem period_iff {U S : Mask} (valid : ∀ d ∈ U, 1 < d) (sub : S ⊆ U) :
    Possible (range (period U)) S ↔ IsCoveringSet S := by
  have hN := Nat.pos_of_ne_zero (period_ne valid)
  have hm (d) (hd : d ∈ S) : 1 < d := valid d (sub hd)
  constructor
  · rintro ⟨a,ha,sol⟩
    refine ⟨hm,fun d => a d,fun z => ?_⟩
    obtain ⟨d,hd,he⟩ := sol _ (mem_range.mpr (rep z hN).isLt)
    refine ⟨d,hd,?_⟩
    have hv : (d : ℤ) ∣ period U := by exact_mod_cast divides_period (sub hd)
    apply ((rep_modEq z hN).symm.of_dvd hv).trans
    exact Int.natCast_modEq_iff.mpr (he.trans (Nat.mod_eq_of_lt (ha d hd)).symm)
  · rintro ⟨_, a,ha⟩
    let r (d : ℕ) := (a d % (d : ℤ)).toNat
    have er (d : ℕ) (hd : d ∈ S) : r d = (rep (a d) (Nat.zero_lt_one.trans (hm d hd))).val := rfl
    refine ⟨r,fun d hd => by rw [er d hd]; exact Fin.isLt _,fun z _ => ?_⟩
    obtain ⟨d,hd,he⟩ := ha z
    have hp := Nat.zero_lt_one.trans (hm d hd)
    have h := Int.natCast_modEq_iff.mp (he.trans (rep_modEq (a d) hp).symm)
    exact ⟨d,hd,Eq.trans h (Nat.mod_eq_of_lt (rep (a d) hp).isLt)⟩

/-- All irreducible supports within the budget at once. -/
def spectrum (U : Mask) (k T : ℕ) (J : Finset Cut) : Collection :=
  minimal (portfolio (range (period U)) U k T J)

theorem spectrum_iff {U S : Mask} {k T : ℕ} {J : Finset Cut} (valid : ∀ d ∈ U, 1 < d) :
    S ∈ spectrum U k T J ↔ S ⊆ U ∧ S.card ≤ k ∧ IsIrreducibleCoveringSet S := by
  rw [spectrum,frontier]
  constructor
  · rintro ⟨sub,cap,h,mn⟩
    exact ⟨sub,cap,(period_iff valid sub).mp h,
      fun A ss hA => mn A ss ((period_iff valid (ss.1.trans sub)).mpr hA)⟩
  · rintro ⟨sub,cap,h,mn⟩
    exact ⟨sub,cap,(period_iff valid sub).mpr h,
      fun A ss hA => mn A ss ((period_iff valid (ss.1.trans sub)).mp hA)⟩

def width (k : ℕ) := max 2 (Nat.sqrt (Nat.sqrt (Nat.log 2 (k+2))))
def threshold (k : ℕ) := 1 + k / (width k + 1)^3
def pool (x : ℕ) : Mask :=
  (Icc 2 x).filter fun d => ∀ p ∈ d.primeFactors, p^2 ≤ x

theorem pool_mem {S : Mask} {x : ℕ} (h : IsIrreducibleCoveringSet S) (hx : ∀ d ∈ S, d ≤ x) :
    S ⊆ pool x := by
  intro d hd
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1.1 d hd,hx d hd⟩,fun p hp => ?_⟩
  obtain ⟨hp,dv,_⟩ := Nat.mem_primeFactors.mp hp
  exact power_bound h hp (by decide : 0 < 1)
    (by simpa using dv.trans (divides_period hd)) hx

def layer (k x : ℕ) : Collection :=
  (spectrum (pool x) k (threshold k) (cuts (width k))).filter fun S => S.card = k

theorem layer_iff {k x : ℕ} {S : Mask} :
    S ∈ layer k x ↔ IsIrreducibleCoveringSet S ∧ S.card = k ∧ ∀ d ∈ S, d ≤ x := by
  have h (d) (hd : d ∈ pool x) : 1 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  rw [layer,mem_filter,spectrum_iff h]
  constructor
  · rintro ⟨⟨sub,_,hi⟩,e⟩
    exact ⟨hi,e,fun d hd => (mem_Icc.mp (mem_filter.mp (sub hd)).1).2⟩
  · rintro ⟨hi,e,hx⟩
    exact ⟨⟨pool_mem hi hx,e.le,hi⟩,e⟩

def heights (k x : ℕ) := (layer k x).image (fun S => S.sup id)

theorem heights_iff {k x n : ℕ} :
    n ∈ heights k x ↔ n ∈ largestModulus k ∧ n ≤ x := by
  simp only [heights,mem_image,layer_iff]
  constructor
  · rintro ⟨S,h,rfl⟩
    obtain ⟨hi,e,hx⟩ := h
    obtain ⟨t,ht,he⟩ := exists_mem_eq_sup S hi.1.nonempty id
    exact ⟨⟨S,hi,e,he ▸ ht,fun _ hz => le_sup (f := id) hz⟩, Finset.sup_le_iff.mpr hx⟩
  · rintro ⟨⟨S,hi,e,hm⟩,hx⟩
    have hh : ∀ d ∈ S, d ≤ n := fun _ h => hm.2 h
    have he : S.sup id = n := le_antisymm (Finset.sup_le_iff.mpr hh) (le_sup (f := id) hm.1)
    exact ⟨S,⟨hi,e,fun d h => (hh d h).trans hx⟩,he⟩

end Erdos1189.Grid
