import Erdos1189.Low

namespace Erdos1189.Low
open Finset
open scoped Classical
noncomputable section

def Miss (T : Finset ℕ) (a : ℕ → ℤ) (z : ℤ) := ∀ m ∈ T, ¬ z ≡ a m [ZMOD m]

variable {L : ℕ} {T : Finset ℕ} {a : ℕ → ℤ}

theorem hole (sub : T ⊆ base L) (a : ℕ → ℤ) : ∃ z, Miss T a z := by
  by_contra h
  unfold Miss at h
  push Not at h
  exact fails sub ⟨fun _ hm => (bounds (sub hm)).1,a,h⟩

/-- If at most one class is missed, no low modulus can be absent.
The auxiliary modulus is forced in an irreducible core. -/
theorem complete (hL : 5 ≤ L) (sub : T ⊆ base L)
    (one : ∀ x y, Miss T a x → Miss T a y → x ≡ y [ZMOD clock L]) : T = base L := by
  obtain ⟨z,hz⟩ := hole sub a
  let N := clock L
  have hn : N ∉ T := fun h => clock_outside hL (sub h)
  have hc : IsCoveringSet (insert N T) := by
    refine ⟨fun m hm => ?_,fun m => if m = N then z else a m,fun x => ?_⟩
    · rcases mem_insert.mp hm with rfl|h
      · exact big (by omega)
      · exact (bounds (sub h)).1
    by_cases h : Miss T a x
    · exact ⟨N,mem_insert_self ..,by simpa using one _ _ h hz⟩
    unfold Miss at h
    push Not at h
    obtain ⟨m,hm,hit⟩ := h
    have ne : m ≠ N := by rintro rfl; contradiction
    exact ⟨m,mem_insert_of_mem hm,by simpa [ne] using hit⟩
  obtain ⟨S,hS,c⟩ := reduce_to_irreducible hc
  have u : N ∈ S := by
    by_contra bad
    have s : S ⊆ T := by
      intro m hm
      rcases mem_insert.mp (hS hm) with rfl|h
      · contradiction
      · exact h
    exact fails (s.trans sub) c.1
  have d : period S = N := by
    refine Nat.dvd_antisymm (lcm_dvd fun m hm => ?_) (divides_period u)
    rcases mem_insert.mp (hS hm) with rfl|h
    · exact dvd_refl _
    · exact reads (sub h)
  have sc := simpson c
  rw [d] at sc
  have st := card_le_card hS
  rw [card_insert_of_notMem hn] at st
  have sb : (base L).card ≤ cost N := fit (Subset.refl _) (clock_ne _) fun _ hm => reads hm
  exact eq_of_subset_of_card_le sub (by omega)

def center (L m : ℕ) : ℕ :=
  if h : ∃ p, Being L m p then m / h.choose else 0

theorem at_row {p j i : ℕ} (hp : p.Prime) (cut : p ^ (j+1) ≤ L)
    (hi : 0 < i) (hi' : i < p) :
    center L (p^(j+1)*i) = p^j * i := by
  have hp' : Being L (p^(j+1)*i) p := ⟨hp,j,i,cut,hi,hi',rfl⟩
  have e := (show ∃ r, Being L (p^(j+1)*i) r from ⟨p,hp'⟩)
  have eq : e.choose = p := le_antisymm (largest hp' e.choose_spec.1 (first e.choose_spec))
    (largest e.choose_spec hp (first hp'))
  rw [center,dite_eq_left e,eq,pow_succ',mul_assoc,Nat.mul_div_cancel_left _ hp.pos]

/-- At the first missing power, the smaller multiplier has already
been read. This removes any dependency on choices of CRT lifts. -/
theorem low_nat (z : ℕ) (miss : ∀ m ∈ base L, ¬ z ≡ center L m [MOD m]) :
    clock L ∣ z := by
  refine lcm_dvd ?_
  intro n
  change n ∈ Icc 1 L → n ∣ z
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨hn₀,hnL⟩ := mem_Icc.mp hn
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    rintro p (_|j) hp hpn
    · simp
    have le := Nat.le_of_dvd hn₀ hpn
    have cut := le.trans hnL
    have pl : p ≤ n := (Nat.le_self_pow (by omega : j+1 ≠ 0) p).trans le
    have pj : p^j < n := (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self j)).trans_le le
    have dz := ih _ pj (mem_Icc.mpr ⟨pow_pos hp.pos _,pj.le.trans hnL⟩)
    obtain ⟨w,hw⟩ := dz
    let i := w % p
    have il : i < p := Nat.mod_lt _ hp.pos
    by_cases h : i = 0
    · rw [hw,pow_succ]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h)
    have ip := Nat.pos_of_ne_zero h
    have di := ih _ (il.trans_le pl) (mem_Icc.mpr ⟨ip,(il.le.trans pl).trans hnL⟩)
    have mem : p^(j+1)*i ∈ base L := mem_base.mpr ⟨p,hp,j,i,cut,ip,il,rfl⟩
    apply False.elim
    apply miss _ mem
    rw [at_row hp cut ip il,← Nat.modEq_and_modEq_iff_modEq_mul ((coprime hp ip il).pow_left _)]
    constructor
    · rw [hw,pow_succ]
      exact Nat.ModEq.mul_left' _ (show w ≡ i [MOD p] from (Nat.mod_mod _ _).symm)
    · exact (Nat.modEq_zero_iff_dvd.mpr di).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).symm

theorem low_int (z : ℤ) (miss : Miss (base L) (fun m => ↑(center L m)) z) :
    z ≡ 0 [ZMOD clock L] := by
  let w := (z % (clock L : ℤ)).toNat
  have he : (w : ℤ) ≡ z [ZMOD clock L] := by
    have nz : (clock L : ℤ) ≠ 0 := by exact_mod_cast clock_ne L
    unfold w
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nz)]
    exact Int.emod_emod _ _
  apply he.symm.trans
  rw [Int.modEq_zero_iff_dvd,Int.natCast_dvd_natCast]
  apply low_nat
  intro m hm hit
  apply miss m hm
  exact (he.symm.of_dvd (by exact_mod_cast reads hm)).trans (Int.natCast_modEq_iff.mpr hit)
end
end Erdos1189.Low
