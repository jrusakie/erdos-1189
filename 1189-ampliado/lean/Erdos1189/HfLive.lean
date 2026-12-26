import Erdos1189.HfLift
import Erdos1189.HbRoom
import Erdos1189.HcTail

/-! A comparison within winning stable families. A prescribed irreducible
trace of fixed size greater than m prevents every win on at most m rows.
Lower the rank in the stock outside that trace before adding it. -/
namespace Erdos1189.Sieved
open Finset Filter Grid Shell
open scoped Classical

noncomputable def live (U : Mask) (j m : ℕ) :=
  (level U j).filter (fun D => IsCoveringSet D ∧
    ∀ T ⊆ D, T.card ≤ m → ¬ IsCoveringSet T)

namespace Hf
variable {U A F : Mask} {K m : ℕ}

theorem bounded (h : IsIrreducibleCoveringSet A) (a : A.card ≤ m) :
    A ⊆ Icc 2 (2^m) := by
  intro d hd
  exact mem_Icc.mpr ⟨h.1.1 d hd,(modulus_bound h d hd).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans a))⟩

private theorem avoid (h : IsIrreducibleCoveringSet F) (a : m < F.card)
    (b : 2^m ≤ K) (s : A ⊆ U \ Icc 2 K) :
    ∀ T ⊆ A ∪ F, T.card ≤ m → ¬ IsCoveringSet T := by
  intro T sub c w
  obtain ⟨P,t,irr⟩ := reduce_to_irreducible w
  have le := (card_le_card t).trans c
  have small : P ⊆ Icc 2 K := (bounded irr le).trans (Icc_subset_Icc_right b)
  have incl : P ⊆ F := by
    intro i hi
    exact (mem_union.mp (sub (t hi))).resolve_left fun e => (mem_sdiff.mp (s e)).2 (small hi)
  exact h.2 P ⟨incl,fun f => a.not_ge ((card_le_card f).trans le)⟩ irr.1

theorem append_le (v : ∀ i ∈ U, 1 < i) (h : IsIrreducibleCoveringSet F)
    (a : m < F.card) (b : 2^m ≤ K) (low : F ⊆ Icc 2 K) (sub : Icc 2 K ⊆ U) (j : ℕ) :
    (level (U \ Icc 2 K) j).card ≤ (live U (j+F.card) m).card := by
  have sf : Stable F := Profile.inside_irreducible h
  have dis (D) (e : D ∈ level (U \ Icc 2 K) j) : Disjoint D F :=
    disjoint_left.mpr fun _ d f =>
      (mem_sdiff.mp ((mem_level.mp e).1 d)).2 (low f)
  apply card_le_card_of_injOn (fun D => D ∪ F)
  · intro D e
    obtain ⟨s,c,st⟩ := mem_level.mp e
    have inc := union_subset (s.trans sdiff_subset) (low.trans sub)
    refine mem_filter.mpr ⟨mem_level.mpr ⟨inc,?_,st.union sf⟩,
      extend_cover h.1 (fun i z => v i (inc z)) subset_union_right,avoid h a b s⟩
    exact (card_union_of_disjoint (dis D e)).trans (congrArg (· + F.card) c)
  intro D hd E he eq
  have back (A : Mask) (t : A ∈ level (U \ Icc 2 K) j) : (A ∪ F) \ F = A := by
    apply Subset.antisymm
    · intro d hd
      obtain ⟨m,e⟩ := mem_sdiff.mp hd
      exact (mem_union.mp m).resolve_right e
    intro d hd
    exact mem_sdiff.mpr ⟨mem_union_left _ hd,disjoint_left.mp (dis A t) hd⟩
  exact (back D hd).symm.trans ((congrArg (· \ F) eq).trans (back E he))

theorem shifted_room (c : ℕ) :
    ∀ᶠ k : ℕ in atTop, Room (Fixed.finalStock k) (k-c) := by
  obtain ⟨C,u⟩ := pointwise_linear
  filter_upwards [whole_cost (C+1) 8 (by omega),eventually_ge_atTop 5,
    eventually_ge_atTop (2*c)] with k pay l big
  let x := (erdos_1189.parts.ii.answer k).1
  have bound : x ≤ (C+1)*k := (u k l).2.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))
  have cap : Fixed.finalStock k ⊆ capped x := by
    intro d hd
    obtain ⟨S,h,m,v⟩ := (Hull.stock_iff x d).mp hd
    exact cap_mem h v m
  intro D sub h
  have small := pay x bound D (sub.trans cap)
  obtain ⟨A,ha,a,g⟩ := h.protect (fun d hd => Hull.valid x d (sub hd))
  exact ⟨A,ha,by omega,g⟩

end Hf

theorem live_compare (q m : ℕ) : ∃ r C : ℕ, ∀ᶠ k : ℕ in atTop,
    (level (Fixed.finalStock k) (k+r)).card ≤ C * (live (Fixed.finalStock k) (k+q) m).card := by
  obtain ⟨F,h,c⟩ := (admissible_size (m+5)).mpr (by omega)
  let K := 2^F.card
  let b := Hf.pad K
  let w := 12+b*(b+1)
  let W := Hull.stockAt w
  have st : Stable W := stable_stock w
  have full : Icc 2 (Hf.pad K) ⊆ W := small_in_pool le_rfl
  have low : F ⊆ Icc 2 K := Hf.bounded h le_rfl
  have le := card_le_card low
  rw [Nat.card_Icc] at le
  have short : 2^m ≤ K := Nat.pow_le_pow_right (by decide) (by omega : m ≤ F.card)
  refine ⟨q+K-F.card,2^W.card * 2,?_⟩
  filter_upwards [Hf.shifted_room F.card,small_deficit 8,eventually_ge_atTop w,
    eventually_ge_atTop (16*F.card+5)] with k room slim big l
  let U := Fixed.finalStock k
  let V := U \ Icc 2 K
  have v : ∀ i ∈ U, 1 < i := Hull.valid _
  have sub : W ⊆ U :=
    pool_mono (big.trans ((Nat.le_succ k).trans (size_lower (Dense.answer_least (by omega : 5 ≤ k)).1)))
  have tight : 8*(U.card-k) < k := slim
  have vu : V ⊆ U := sdiff_subset
  have gap : 4*(V.card-(k-F.card)) ≤ k-F.card := by
    have := card_le_card vu
    omega
  have rr : Room V (k-F.card) := fun D s => room D (s.trans vu)
  let j := k-F.card+q
  have bill := layers_size rr (by omega) gap (Nat.le_add_right (k-F.card) q)
  have insert := Hf.append_le v h (by omega : m < F.card) short low
    (((Hf.low K).trans full).trans sub) j
  rw [show j+F.card = k+q by unfold j; omega] at insert
  rw [show k+(q+K-F.card) = j+K by unfold j; omega,mul_assoc]
  exact (Hf.project_le v st full sub j).trans (Nat.mul_le_mul_left _
    (bill.trans (Nat.mul_le_mul_left _ insert)))

end Erdos1189.Sieved
