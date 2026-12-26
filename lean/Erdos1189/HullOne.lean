import Erdos1189.HullSeats

namespace Erdos1189.Shell.Hull
open Finset Low
open scoped Classical
noncomputable section

variable {x d m i j y p q N : ℕ} {S : Finset ℕ}


/-! Truncate the lower rows at the actual height, keeping a single
common residue on every label satisfying the sharper prime test. -/

def bottom (x : ℕ) := (base x).filter (· ≤ x)

theorem one_nat (z : ℕ) (miss : ∀ m ∈ bottom x, ¬ z ≡ center x m [MOD m])
    (a : 0 < d) (f : Fits x d) : d ∣ z := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    rintro p (_|j) hp hpn
    · simp
    have le := Nat.le_of_dvd a hpn
    have cap := f p hp _ (Nat.succ_pos j) hpn
    have cut := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos p)) cap
    have pl : p ≤ p^(j+1) := Nat.le_self_pow (by omega) _
    have pj : p^j < d := (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self j)).trans_le le
    have dz := ih _ pj (pow_pos hp.pos _)
      (fits_of_dvd f ((pow_dvd_pow _ (Nat.le_succ j)).trans hpn))
    obtain ⟨w,hw⟩ := dz
    let i := w % p
    have il : i < p := Nat.mod_lt _ hp.pos
    by_cases h : i = 0
    · rw [hw,pow_succ]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h)
    have ip := Nat.pos_of_ne_zero h
    have di := ih _ (il.trans_le (pl.trans le)) ip (fits_small
      ((Nat.mul_le_mul (il.le.trans pl) (Nat.succ_le_succ il.le)).trans cap) ip)
    have mem : p^(j+1)*i ∈ bottom x := mem_filter.mpr
      ⟨mem_base.mpr ⟨p,hp,j,i,cut,ip,il,rfl⟩,(Nat.mul_le_mul_left _ (by omega : i ≤ p+1)).trans cap⟩
    apply False.elim
    apply miss _ mem
    rw [at_row hp cut ip il,← Nat.modEq_and_modEq_iff_modEq_mul ((coprime hp ip il).pow_left _)]
    constructor
    · rw [hw,pow_succ]
      exact Nat.ModEq.mul_left' _ (show w ≡ i [MOD p] from (Nat.mod_mod _ _).symm)
    · exact (Nat.modEq_zero_iff_dvd.mpr di).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).symm

theorem one_int (z : ℤ) (miss : Miss (bottom x) (fun m => ↑(center x m)) z)
    (e : d ∈ labels x) : z ≡ 0 [ZMOD d] := by
  obtain ⟨u,v,_,f⟩ := mem_labels.mp e
  let w := (z % (clock x : ℤ)).toNat
  have he : (w : ℤ) ≡ z [ZMOD clock x] := by
    have nz : (clock x : ℤ) ≠ 0 := by exact_mod_cast clock_ne x
    unfold w
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nz)]
    exact Int.emod_emod _ _
  have pd := Nat.zero_lt_one.trans u
  apply (he.symm.of_dvd (by exact_mod_cast ticks pd v : (d:ℤ) ∣ clock x)).trans
  rw [Int.modEq_zero_iff_dvd,Int.natCast_dvd_natCast]
  apply one_nat w _ pd f
  intro m hm hit
  apply miss m hm
  exact (he.symm.of_dvd (by exact_mod_cast reads (mem_filter.mp hm).1)).trans
    (Int.natCast_modEq_iff.mpr hit)

theorem completes (d₁ : d ∈ labels x) (d₂ : d ∉ base x) :
    IsCoveringSet (insert d (bottom x)) := by
  refine ⟨fun m l => ?_,fun m => if m=d then 0 else ↑(center x m),fun z => ?_⟩
  · rcases mem_insert.mp l with rfl|a
    · exact (mem_labels.mp d₁).1
    exact (bounds (mem_filter.mp a).1).1
  by_cases h : Miss (bottom x) (fun m => ↑(center x m)) z
  · exact ⟨d,mem_insert_self ..,by simpa using one_int _ h d₁⟩
  unfold Miss at h
  push Not at h
  obtain ⟨m,hm,hit⟩ := h
  have n : m ≠ d := fun a => d₂ (a ▸ (mem_filter.mp hm).1)
  exact ⟨m,mem_insert_of_mem hm,by simpa [n] using hit⟩

end
end Erdos1189.Shell.Hull
