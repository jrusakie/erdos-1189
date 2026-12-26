import Erdos1189.ProfilePair
import Erdos1189.SignedMinimum
namespace Erdos1189.RankGap
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open scoped Classical

/-! Read the marked rows of the whole balanced matrix. One index
uses its own modulus as exponent at each nonzero coordinate. -/

def pin (S : Mask) : Index :=
  ⟨S.erase 0, (fun i => if i ∈ S then i else 0), by
    intro i
    by_cases h : i ∈ S <;> simp [h]⟩

def slots (U : Mask) (k m : ℕ) :=
  (register U k (m+1)).filter fun e => decide (e.support.card = k ∧ e = pin e.support)

def names (U : Mask) (k m : ℕ) := (slots U k m).map Finsupp.support

theorem pin_at (S : Mask) (i : ℕ) : pin S i = if i ∈ S then i else 0 :=
  rfl

theorem pin_eq (S : Mask) : pin S = Pattern.trace id S := by
  ext i
  exact (Pattern.weight_at id S i).symm

theorem support (v : ∀ i ∈ U, 1 < i) (s : S ⊆ U) : (pin S).support = S := by
  rw [pin_eq]
  exact Pattern.trace_support (a:=id) fun i h => (v i (s h)).bot_lt

theorem balanced (s : S ⊆ U) : period U ∣ load (period U) (pin S) := by
  rw [pin_eq,Pattern.trace_load]
  apply Finset.dvd_sum
  intro i h
  change period U ∣ i*(period U/i)
  rw [Nat.mul_div_cancel' (divides_period (s h))]

theorem inside (v : ∀ i ∈ U, 1 < i) (l : ∀ i ∈ U, i ≤ m+2)
    (s : S ⊆ U) (c : S.card ≤ k) : On U k (m+1) (period U) (pin S) := by
  refine ⟨by rw [Span.Valid,support v s]; exact ⟨s,c⟩,fun i h => ?_,balanced s⟩
  rw [pin_at]
  split
  · exact l _ h
  exact Nat.zero_le _

theorem names_distinct (U : Mask) (k m : ℕ) : (names U k m).Nodup := by
  apply List.Nodup.map_on _ (List.Nodup.filter _ (List.nodup_dedup _))
  intro e h f t a
  exact (of_decide_eq_true (List.mem_filter.mp h).2).2.trans
    ((congrArg pin a).trans (of_decide_eq_true (List.mem_filter.mp t).2).2.symm)

theorem names_spec (v : ∀ i ∈ U, 1 < i) (l : ∀ i ∈ U, i ≤ m+2) :
    (names U k m).toFinset = U.powersetCard k := by
  ext S
  rw [List.mem_toFinset,names,List.mem_map,mem_powersetCard]
  constructor
  · rintro ⟨e,h,rfl⟩
    obtain ⟨a,t⟩ := List.mem_filter.mp h
    exact ⟨(entry_iff.mp (register_iff.mp a)).1.1,(of_decide_eq_true t).1⟩
  rintro ⟨s,c⟩
  exact ⟨pin S,List.mem_filter.mpr ⟨register_iff.mpr (entry_iff.mpr (inside v l s c.le)),
    decide_eq_true (by rw [support v s]; exact ⟨c,rfl⟩)⟩,support v s⟩

end Erdos1189.RankGap
