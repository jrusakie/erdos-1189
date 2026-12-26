import Erdos1189.Holes
import Erdos1189.Census
import Mathlib.Data.Nat.ChineseRemainder

/-! CRT coordinates. A tag divides the low clock and every large prime
is used at a unique coordinate. -/
namespace Erdos1189.Box
open Finset Low
open scoped Classical
noncomputable section

variable {V R : Type} {L : ℕ}

structure Distinct (q : V → ℕ) (L : ℕ) : Prop where
  prime : ∀ i, Nat.Prime (q i)
  large : ∀ i, L < q i
  inject : Function.Injective q

variable {q : V → ℕ}

theorem Distinct.sep (h : Distinct q L) {i j : V} (ne : i ≠ j) :
    (q i).Coprime (q j) := (Nat.coprime_primes (h.prime i) (h.prime j)).mpr (h.inject.ne ne)

theorem Distinct.low (h : Distinct q L) (i : V) : ¬ q i ∣ clock L := by
  intro hd
  have he : 0 < (clock L).factorization (q i) :=
    ((h.prime i).pow_dvd_iff_le_factorization (clock_ne L)).mp (by rwa [pow_one])
  unfold clock at he
  rw [factorization_lcm (f:=id) (fun m (hm : m ∈ Icc 1 L) =>
    ne_of_gt (mem_Icc.mp hm).1),Finset.lt_sup_iff] at he
  obtain ⟨m,hm,he⟩ := he
  obtain ⟨mp,ml⟩ := mem_Icc.mp hm
  have d : q i ^ 1 ∣ m :=
    ((h.prime i).pow_dvd_iff_le_factorization (Nat.ne_of_gt mp)).mpr he
  rw [pow_one] at d
  exact (h.large i).not_ge ((Nat.le_of_dvd mp d).trans ml)

theorem Distinct.tag (h : Distinct q L) (i : V) {t : ℕ} (ht : t ∣ clock L) :
    (q i).Coprime t := (h.prime i).coprime_iff_not_dvd.mpr fun d => h.low i (d.trans ht)

def volume (q : V → ℕ) (A : Finset V) := ∏ i ∈ A, q i

theorem volume_dvd {i : V} {A : Finset V} (hi : i ∈ A) :
    q i ∣ volume q A := dvd_prod_of_mem _ hi

theorem Distinct.split (h : Distinct q L) {t : ℕ} (ht : t ∣ clock L)
    {A : Finset V} (i : V) : q i ∣ t * volume q A ↔ i ∈ A := by
  refine ⟨fun d => ?_,fun hi => (volume_dvd hi).trans (dvd_mul_left _ _)⟩
  by_contra hn
  have co : (q i).Coprime (t * volume q A) := (h.tag i ht).mul_right
    (Nat.coprime_prod_right_iff.mpr fun j hj => h.sep (by rintro rfl; contradiction))
  exact (h.prime i).coprime_iff_not_dvd.mp co d

theorem Distinct.volume_pos (h : Distinct q L) (A : Finset V) : 0 < volume q A :=
  Finset.prod_pos fun i _ => (h.prime i).pos

def decode (q : V → ℕ) (z : ℤ) : Vector V := fun i => (z % (q i : ℤ)).toNat

theorem Distinct.valid (h : Distinct q L) (z : ℤ) : Valid q (decode q z) := by
  intro i
  have pos : 0 < (q i : ℤ) := by exact_mod_cast (h.prime i).pos
  exact (Int.toNat_lt (Int.emod_nonneg _ pos.ne')).mpr (Int.emod_lt_of_pos _ pos)

theorem decode_eq {x y : ℤ} {i : V} (he : x ≡ y [ZMOD q i]) :
    decode q x i = decode q y i := congrArg Int.toNat he

theorem Distinct.decode_mod (h : Distinct q L) (z : ℤ) (i : V) :
    (decode q z i : ℤ) ≡ z [ZMOD q i] := by
  have nz : (q i : ℤ) ≠ 0 := by exact_mod_cast (h.prime i).ne_zero
  unfold decode
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nz)]
  exact Int.emod_emod _ _

theorem Distinct.combine [Fintype V] (h : Distinct q L) (z : ℤ) (x : Vector V) :
    ∃ w : ℤ, w ≡ z [ZMOD clock L] ∧ ∀ i, w ≡ (x i : ℤ) [ZMOD q i] := by
  let u := (z % (clock L : ℤ)).toNat
  have hu : (u : ℤ) ≡ z [ZMOD clock L] := by
    have nz : (clock L : ℤ) ≠ 0 := by exact_mod_cast clock_ne L
    unfold u
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nz)]
    exact Int.emod_emod _ _
  obtain ⟨v,hv⟩ := Nat.chineseRemainderOfFinset x q univ
    (fun i _ => (h.prime i).ne_zero) (fun _ _ _ _ he => h.sep he)
  have hc : (clock L).Coprime (∏ i, q i) :=
    Nat.coprime_prod_right_iff.mpr fun i _ => (h.tag i (dvd_refl _)).symm
  obtain ⟨w,hw,hw'⟩ := Nat.chineseRemainder hc u v
  exact ⟨w,(Int.natCast_modEq_iff.mpr hw).trans hu, fun i => Int.natCast_modEq_iff.mpr
    ((hw'.of_dvd (dvd_prod_of_mem _ (mem_univ i))).trans (hv i (mem_univ _)))⟩

theorem Distinct.realize [Fintype V] (h : Distinct q L) (z : ℤ) (x : Vector V)
    (hx : Valid q x) : ∃ w : ℤ, w ≡ z [ZMOD clock L] ∧ decode q w = x := by
  obtain ⟨w,hw,hit⟩ := h.combine z x
  refine ⟨w,hw,funext fun i => (decode_eq (q:=q) (i:=i) (hit i)).trans ?_⟩
  simp only [decode,← Int.natCast_mod,Nat.mod_eq_of_lt (hx i),Int.toNat_natCast]

theorem Distinct.encode (h : Distinct q L) {t : ℕ} (ht : t ∣ clock L)
    {A : Finset V} {z w : ℤ} (hz : z ≡ w [ZMOD t])
    (hm : ∀ i ∈ A, z ≡ w [ZMOD q i]) : z ≡ w [ZMOD (t * volume q A : ℕ)] := by
  have prod : z ≡ w [ZMOD volume q A] := by
    induction A using Finset.induction_on with
    | empty => simp [volume,Int.modEq_iff_dvd]
    | @insert i A hi ih =>
      have co : (q i).Coprime (volume q A) := Nat.coprime_prod_right_iff.mpr
        fun j hj => h.sep (by rintro rfl; contradiction)
      rw [volume,prod_insert hi,Nat.cast_mul,← Int.modEq_and_modEq_iff_modEq_mul
        (by simpa only [Int.natAbs_natCast,volume] using co)]
      exact ⟨hm _ (mem_insert_self ..),ih fun _ he => hm _ (mem_insert_of_mem he)⟩
  have co : t.Coprime (volume q A) :=
    Nat.coprime_prod_right_iff.mpr fun i _ => (h.tag i ht).symm
  rw [Nat.cast_mul,← Int.modEq_and_modEq_iff_modEq_mul
    (by simpa only [Int.natAbs_natCast,volume] using co)]
  exact ⟨hz,prod⟩

theorem all_ticks {x y : ℤ} (h : ∀ t ∈ Icc 1 L, x ≡ y [ZMOD t]) :
    x ≡ y [ZMOD clock L] := by
  rw [Int.modEq_iff_dvd,Int.natCast_dvd]
  exact lcm_dvd fun t ht => Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp (h t ht))
end
end Erdos1189.Box
