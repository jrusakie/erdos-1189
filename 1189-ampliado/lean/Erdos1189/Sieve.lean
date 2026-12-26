import Erdos1189.Simpson
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# An arithmetic sieve

For a fixed set of moduli the alternating sum counts residue tuples
which cover one period. The terms of the sum use only projections of
sets of positions modulo the individual integers.
-/

open Finset
namespace Erdos1189

def spare (T : Finset ℕ) (m : ℕ) := m - (T.image (· % m)).card

def sieve (N : ℕ) (M : Finset ℕ) : ℤ :=
  ∑ T ∈ (range N).powerset, (-1 : ℤ) ^ T.card * ∏ m ∈ M, (spare T m : ℤ)

def deletion (N : ℕ) (M : Finset ℕ) : ℤ :=
  ∑ m ∈ M, sieve N (M.erase m)

def test (N : ℕ) (M : Finset ℕ) : Prop := 0 < sieve N M ∧ deletion N M = 0

noncomputable section
open scoped Classical
variable {N : ℕ} {M : Finset ℕ}

abbrev Tuple (M : Finset ℕ) := ∀ m : M, Fin m.val

def misses (M : Finset ℕ) (x : ℕ) : Finset (Tuple M) :=
  univ.filter (fun a => ∀ m, x % m.val ≠ (a m).val)

def winners (N : ℕ) (M : Finset ℕ) : Finset (Tuple M) :=
  (range N).inf fun x => (misses M x)ᶜ

theorem mem_finite_inf {A B : Type*} [Fintype B] [DecidableEq B] {s : Finset A} {f : A → Finset B} {b : B} :
    b ∈ s.inf f ↔ ∀ i ∈ s, b ∈ f i := by
  simp only [← singleton_subset_iff, Finset.le_inf_iff]

@[simp] theorem mem_winners {a : Tuple M} :
    a ∈ winners N M ↔ ∀ x < N, ∃ m : M, x % m.val = (a m).val := by
  simp [winners, mem_finite_inf, misses]

theorem spare_card (T : Finset ℕ) (m : ℕ) (hm : 0 < m) :
    (univ.filter fun a : Fin m => ∀ x ∈ T, x % m ≠ a.val).card = spare T m := by
  let f (x : ℕ) : Fin m := ⟨x % m, Nat.mod_lt _ hm⟩
  have he : (univ.filter fun a : Fin m => ∀ x ∈ T, x % m ≠ a.val) = univ \ T.image f := by
    ext a
    simp [f, Fin.ext_iff]
  rw [he, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  unfold spare
  rw [← card_image_of_injective (T.image f) Fin.val_injective, image_image]
  rfl

theorem missed_card (h : ∀ m ∈ M, 1 < m) (T : Finset ℕ) :
    (T.inf (misses M)).card = ∏ m ∈ M, spare T m := by
  let F (m : M) := univ.filter fun a : Fin m.val => ∀ x ∈ T, x % m.val ≠ a.val
  have he : T.inf (misses M) = Fintype.piFinset F := by
    ext a
    simp only [mem_finite_inf, misses, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, F]
    exact ⟨fun h m x hx => h x hx m, fun h x hx m => h m x hx⟩
  rw [he, Fintype.card_piFinset, ← prod_coe_sort M (spare T)]
  exact prod_congr rfl fun m _ => spare_card T m.val (Nat.zero_lt_one.trans (h m m.property))

theorem sieve_eq (N : ℕ) (h : ∀ m ∈ M, 1 < m) :
    sieve N M = (winners N M).card := by
  unfold winners sieve
  rw [inclusion_exclusion_card_inf_compl]
  simp_rw [missed_card h, Nat.cast_prod]

def rep (z : ℤ) {m : ℕ} (hm : 0 < m) : Fin m :=
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  ⟨(z % (m : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ hm'.ne')).mpr (Int.emod_lt_of_pos _ hm')⟩

theorem rep_modEq (z : ℤ) {m : ℕ} (hm : 0 < m) :
    ((rep z hm).val : ℤ) ≡ z [ZMOD m] := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  change (((z % (m : ℤ)).toNat : ℤ)) ≡ z [ZMOD m]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm'.ne')]
  exact Int.emod_emod _ _

theorem sieve_pos_iff (hN : 0 < N) (h : ∀ m ∈ M, 1 < m) (hd : ∀ m ∈ M, m ∣ N) :
    0 < sieve N M ↔ IsCoveringSet M := by
  rw [sieve_eq N h, Nat.cast_pos, card_pos]
  constructor
  · rintro ⟨a, ha⟩
    let r (m : ℕ) : ℤ := if hm : m ∈ M then (a ⟨m, hm⟩).val else 0
    refine ⟨h, r, fun z => ?_⟩
    obtain ⟨m, hm⟩ := mem_winners.mp ha (rep z hN).val (rep z hN).isLt
    refine ⟨m.val, m.property, ?_⟩
    have hd' : (m.val : ℤ) ∣ N := by exact_mod_cast hd _ m.property
    apply ((rep_modEq z hN).symm.of_dvd hd').trans
    simp only [r, dite_eq_left m.property, Int.natCast_modEq_iff]
    exact hm.trans (Nat.mod_eq_of_lt (a m).isLt).symm
  · rintro ⟨_, a, ha⟩
    refine ⟨fun m => rep (a m) (Nat.zero_lt_one.trans (h _ m.property)), mem_winners.mpr ?_⟩
    intro x _
    obtain ⟨m, hm, he⟩ := ha x
    have hp := Nat.zero_lt_one.trans (h _ hm)
    refine ⟨⟨m, hm⟩, ?_⟩
    have he' := Int.natCast_modEq_iff.mp (he.trans (rep_modEq (a m) hp).symm)
    exact Eq.trans he' (Nat.mod_eq_of_lt (rep (a m) hp).isLt)

end
end Erdos1189
