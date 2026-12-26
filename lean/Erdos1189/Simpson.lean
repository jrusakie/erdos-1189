import Erdos1189.Expansion

/-!
# Simpson's inequality and the cutoff

We use integer representatives throughout. Minimality under removal at
a fixed assignment follows from irreducibility under arbitrary reassignment.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos1189

def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ T : Finset ℕ, T ⊂ M → ¬ IsCoveringSet T

def period (M : Finset ℕ) : ℕ := M.lcm id

def cost (L : ℕ) : ℕ := ∑ p ∈ L.primeFactors, L.factorization p * (p - 1)

variable {M : Finset ℕ}

theorem IsCoveringSet.nonempty (h : IsCoveringSet M) : M.Nonempty := by
  obtain ⟨a, ha⟩ := h.2
  obtain ⟨m, hm, -⟩ := ha 0
  exact ⟨m, hm⟩

theorem period_ne (h : ∀ m ∈ M, 1 < m) : period M ≠ 0 :=
  lcm_ne_zero_iff.mpr fun m hm => ne_of_gt (Nat.zero_lt_one.trans (h m hm))

theorem divides_period {m : ℕ} (hm : m ∈ M) : m ∣ period M := dvd_lcm hm

theorem active (h : ∀ m ∈ M, 1 < m) (j : Place (period M)) :
    ∃ m : M, j ∈ support (period M) m.val := by
  have hj : j.snd.val < (M.lcm id).factorization j.fst.val := j.snd.isLt
  rw [factorization_lcm (f := id) (fun m hm => ne_of_gt (Nat.zero_lt_one.trans (h m hm))),
    Finset.lt_sup_iff] at hj
  obtain ⟨m, hm, he⟩ := hj
  exact ⟨⟨m, hm⟩, mem_support.mpr he⟩

theorem modEq_iff_words {L n : ℕ} (hL : L ≠ 0) (hn : n ∣ L) (x y : ℤ) :
    x ≡ y [ZMOD n] ↔ letters L x ∈ cylinder (support L n) (letters L y) := by
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL
  have hv : (n : ℤ) ∣ L := by exact_mod_cast hn
  have hx : ((x % (L : ℤ)).toNat : ℤ) ≡ x [ZMOD n] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg x hL')]
    exact Int.ModEq.of_dvd hv (Int.emod_emod _ _)
  change _ ↔ encode L (x % (L : ℤ)).toNat ∈ cylinder (support L n) (letters L y)
  rw [← modEq_iff_letters hL hn]
  exact ⟨fun h => hx.trans h, fun h => hx.symm.trans h⟩

def supports (M : Finset ℕ) (m : M) := support (period M) m.val

theorem minimal_boxes (h : IsIrreducibleCoveringSet M) :
    ∃ a : M → Digits (period M), Minimal (supports M) a := by
  have hL := period_ne h.1.1
  obtain ⟨a, ha⟩ := h.1.2
  refine ⟨fun m => letters (period M) (a m), ?_, ?_⟩
  · intro x
    obtain ⟨z, rfl⟩ := letters_surjective hL x
    obtain ⟨m, hm, he⟩ := ha z
    exact ⟨⟨m, hm⟩, (modEq_iff_words hL (divides_period hm) _ _).mp he⟩
  · intro i
    by_contra! hbad
    apply h.2 (M.erase i) (erase_ssubset i.property)
    refine ⟨fun m hm => h.1.1 m (mem_erase.mp hm).2, a, ?_⟩
    intro z
    obtain ⟨b, hb, hbi⟩ := hbad (letters (period M) z)
    refine ⟨b.val, mem_erase.mpr ⟨fun he => hbi (Subtype.ext he), b.property⟩, ?_⟩
    exact (modEq_iff_words hL (divides_period b.property) _ _).mpr hb

theorem cost_eq_slots (L : ℕ) :
    cost L = ∑ j : Place L, (Fintype.card (Alphabet j) - 1) := by
  unfold cost Place
  rw [Fintype.sum_sigma]
  simp only [Alphabet, Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
  exact (sum_coe_sort L.primeFactors (fun p => L.factorization p * (p - 1))).symm

theorem simpson (h : IsIrreducibleCoveringSet M) : cost (period M) < M.card := by
  obtain ⟨a, ha⟩ := minimal_boxes h
  have ht := slot_bound (supports M) a ha (active h.1.1)
  rwa [Fintype.card_coe, ← cost_eq_slots] at ht

theorem period_le_pow {L : ℕ} (hL : L ≠ 0) : L ≤ 2 ^ cost L := by
  conv_lhs => rw [← card_digits hL]
  rw [cost_eq_slots]
  -- Use the product of digit alphabet sizes.
  unfold Digits Word
  rw [Fintype.card_pi, ← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro j _
  have hx : Fintype.card (Alphabet j) ≠ 0 := Fintype.card_pos.ne'
  have := Nat.lt_two_pow_self (n := Fintype.card (Alphabet j) - 1)
  omega

theorem cutoff (h : IsIrreducibleCoveringSet M) :
    period M ≤ 2 ^ (M.card - 1) :=
  (period_le_pow (period_ne h.1.1)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt (simpson h)))

theorem modulus_bound (h : IsIrreducibleCoveringSet M) (m : ℕ) (hm : m ∈ M) :
    m ≤ 2 ^ (M.card - 1) :=
  (Nat.le_of_dvd (Nat.pos_of_ne_zero (period_ne h.1.1)) (divides_period hm)).trans (cutoff h)

end Erdos1189
