import Erdos1189.Square
import Erdos1189.PeriodScale

/-! Generators for a full period by logarithmically many products. -/
namespace Erdos1189.Fusion
open Finset Grid Transport
variable {a b c : Atom} {A B C : Demand} {U : Mask} {d e r s t z j : ℕ} {F G : Family}

def maxima (U : Mask) := U.filter (fun d => ∀ e ∈ U, d ∣ e → e ≤ d)
def base (U : Mask) (j : ℕ) : Family :=
  if 0 < j then (maxima U).image (fun d => {(d,0)}) else ∅

theorem maximal_multiple (m : d ∈ U) : ∃ e ∈ maxima U, d ∣ e := by
  obtain ⟨e,mem,mx⟩ := exists_max_image (U.filter (fun e => d ∣ e)) id
    ⟨d,mem_filter.mpr ⟨m,dvd_refl d⟩⟩
  obtain ⟨eU,dv⟩ := mem_filter.mp mem
  exact ⟨e,mem_filter.mpr ⟨eU,fun z p h => mx _ (mem_filter.mpr ⟨p,dv.trans h⟩)⟩,dv⟩

theorem base_ok (v : ∀ i ∈ U, 1 < i) (j : ℕ) : Describes U j (Span 1) (base U j) := by
  constructor
  · intro A m
    obtain ⟨h,n⟩ := choice_iff.mp m
    obtain ⟨d,mem,rfl⟩ := mem_image.mp n
    have du := (mem_filter.mp mem).1
    have pos := zero_lt_one.trans (v _ du)
    refine ⟨⟨?_,by rw [card_singleton]; exact h,?_⟩,?_⟩
    · intro a w
      obtain rfl := mem_singleton.mp w
      exact ⟨du,pos⟩
    · intro a w b f _
      exact (mem_singleton.mp w).trans (mem_singleton.mp f).symm
    · intro z l
      rw [show z = 0 by omega]
      exact ⟨_,mem_singleton_self _,Nat.ModEq.refl _⟩
  · intro B b u
    obtain ⟨a,m,w⟩ := u 0 (by decide)
    obtain ⟨e,n,dv⟩ := maximal_multiple (b.1 _ m).1
    have t : 0 < j := (card_pos.mpr ⟨_,m⟩).trans_le b.2.1
    refine ⟨{(e,0)},choice_iff.mpr ⟨t,mem_image_of_mem _ n⟩,?_⟩
    intro z l
    obtain rfl := mem_singleton.mp l
    exact ⟨a,m,dv,w⟩

def power (U : Mask) (j : ℕ) : ℕ → Family
  | 0 => base U j
  | t+1 =>
    let F := power U j t
    Product j F (plus (2^t) F)

theorem power_ok (v : ∀ i ∈ U, 1 < i) (cl : ClosedBelow U) (j t : ℕ) :
    Describes U j (Span (2^t)) (power U j t) := by
  induction t with
  | zero => rw [pow_zero,power]; exact base_ok v _
  | succ t ih => rw [pow_succ,power]; exact square v cl ih

def rounds (U : Mask) := Nat.log 2 (period U) + 1
def whole (U : Mask) (j : ℕ) := power U j (rounds U)

theorem span_iff (v : ∀ i ∈ U, 1 < i) (g : Good U A) :
    Span (2^(rounds U)) A ↔ Span (period U) A := by
  have large : period U < 2 ^ rounds U := Nat.lt_pow_succ_log_self (by decide) _
  constructor
  · exact fun h z b => h z (b.trans large)
  · intro h z _
    obtain ⟨a,m,q⟩ := h (z % period U) (Nat.mod_lt _ (Nat.pos_of_ne_zero (period_ne v)))
    exact ⟨a,m,((Nat.mod_modEq z (period U)).symm.of_dvd
      (divides_period (g a m).1)).trans q⟩

theorem whole_ok (v : ∀ i ∈ U, 1 < i) (cl : ClosedBelow U) (j : ℕ) :
    Describes U j (Span (period U)) (whole U j) := by
  have h := power_ok v cl j (rounds U)
  exact ⟨fun A m => ⟨(h.1 A m).1,(span_iff v (h.1 A m).1.1).mp (h.1 A m).2⟩,
    fun B b z => h.2 B b ((span_iff v b.1).mpr z)⟩

open Filter in
theorem product_count : ∀ᶠ x : ℕ in atTop, ∀ U ⊆ pool x, rounds U ≤ 256 * Nat.sqrt x + 1 := by
  filter_upwards [small_period] with x h U s
  apply Nat.succ_le_succ
  exact (Nat.log_mono_right (b:=2) (h U s)).trans (Nat.log_pow (by decide : 1 < 2) _).le

end Erdos1189.Fusion
