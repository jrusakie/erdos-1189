import Erdos1189.DlBase
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Any proper subfamily of the lower rows leaves at least two
incongruent holes, even with new marks. -/
namespace Erdos1189.Dense.Dl
open Finset Filter Low
open scoped Classical
noncomputable section

structure Setup (n : ℕ) (M : Scope) : Prop where
  primes : ∀ p ∈ M, Nat.Prime p
  two : 2 ∉ M
  big : 2^stride M ≤ n
  spare : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ lowN n M

variable {M : Scope} {n i p q j k r m : ℕ} {T : Scope}

theorem eventually_setup (hm : ∀ p ∈ M, Nat.Prime p) (h2 : 2 ∉ M) :
    ∀ᶠ n : ℕ in atTop, Setup n M := by
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (M.sup id + 3)
  have out : q ∉ M := by
    intro h
    have le : q ≤ M.sup id := le_sup (f:=id) h
    omega
  filter_upwards [eventually_ge_atTop (2^stride M),eventually_ge_atTop q] with n hn hnq
  exact ⟨hm,h2,hn,⟨q,pq,by omega,(prime_dvd_lowN pq).mpr ⟨hnq,out⟩⟩⟩

theorem Setup.read (s : Setup n M) (h : m ∈ base n M) : m ∣ lowN n M :=
  low_reads s.primes s.two s.big h

theorem Setup.legal (s : Setup n M) (h : m ∈ base n M) : 1 < m ∧ m ≤ n^3 :=
  low_bounds s.primes s.big h

theorem Setup.period_big (s : Setup n M) : 1 < lowN n M := by
  obtain ⟨q,hq,_,d⟩ := s.spare
  exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (lowN_ne _ _)) d)

theorem Setup.outside (s : Setup n M) : lowN n M ∉ base n M := by
  intro h
  obtain ⟨p,j,i,hr,e⟩ := mem_base.mp h
  by_cases hp : p = 2
  · obtain ⟨q,hq,hq2,d⟩ := s.spare
    have qle := hr.largest hq (e.symm ▸ d)
    have := hq.two_le
    omega
  have two := (pow_dvd_lowN_iff Nat.prime_two (stride_pos s.primes)).mpr ⟨s.big,s.two⟩
  have cof : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hr.prime).mpr (Ne.symm hp)
  rw [← e,label] at two
  have d : 2^stride M ∣ tag M i := ((cof.pow_left _).pow_right _).dvd_of_dvd_mul_left two
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (tag_pos M i).ne').mp d
  rw [tag_two] at hle
  exact (Nat.mod_lt i (stride_pos s.primes)).not_ge hle

theorem Setup.hole (s : Setup n M) (sub : T ⊆ base n M) (a : ℕ → ℤ) :
    ∃ z, Miss T a z := by
  by_contra h
  unfold Miss at h
  push Not at h
  exact fails sub ⟨fun _ hm => (s.legal (sub hm)).1,a,h⟩

theorem Setup.complete (s : Setup n M) {a : ℕ → ℤ} (sub : T ⊆ base n M)
    (one : ∀ x y, Miss T a x → Miss T a y → x ≡ y [ZMOD lowN n M]) : T = base n M := by
  obtain ⟨z,hz⟩ := s.hole sub a
  let N := lowN n M
  have hn : N ∉ T := fun h => s.outside (sub h)
  have hc : IsCoveringSet (insert N T) := by
    refine ⟨fun m hm => ?_,fun m => if m = N then z else a m,fun x => ?_⟩
    · rcases mem_insert.mp hm with rfl|h
      · exact s.period_big
      · exact (s.legal (sub h)).1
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
    have incl : S ⊆ T := by
      intro m hm
      rcases mem_insert.mp (hS hm) with rfl|h
      · contradiction
      · exact h
    exact fails (incl.trans sub) c.1
  have d : period S = N := by
    refine Nat.dvd_antisymm (lcm_dvd fun m hm => ?_) (divides_period u)
    rcases mem_insert.mp (hS hm) with rfl|h
    · exact dvd_refl _
    · exact s.read (sub h)
  have sc := simpson c
  rw [d] at sc
  have st := card_le_card hS
  rw [card_insert_of_notMem hn] at st
  have sb : (base n M).card ≤ cost N := fit (Subset.refl _) (lowN_ne _ _) fun _ hm => s.read hm
  exact eq_of_subset_of_card_le sub (by omega)

end
end Erdos1189.Dense.Dl
