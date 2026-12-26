import Erdos1189.Bands
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-! Discard the last incomplete block, and vary the weight freely
through the whole remaining interval. -/
namespace Erdos1189.Supply
open Finset
open scoped Classical
noncomputable section

variable {n a : ℕ}

theorem Rich.pow (hn : Rich n) {i j : ℕ} (h : i ≤ j) : n^i ≤ n^j :=
  Nat.pow_le_pow_right hn.positive h

theorem Rich.absorb (hn : Rich n) {c i j : ℕ} (hc : c ≤ n) (h : i < j) : c*n^i ≤ n^j :=
  calc
    _ ≤ n*n^i := Nat.mul_le_mul_right _ hc
    _ = n^(i+1) := (pow_succ' ..).symm
    _ ≤ _ := hn.pow h

theorem Rich.primes (hn : Rich n) (a : ℕ) (lo : 1 ≤ a) (hi : a+1 ≤ 75) :
    n^(a-1) ≤ (band n a).card := by
  apply le_of_mul_le_mul_left _ (by decide : 0 < 4800)
  exact (hn.absorb ((show 4800 ≤ 9600 by decide).trans hn.large)
    (show a-1 < a by omega)).trans (hn.many lo hi)

theorem Rich.card (_hn : Rich n) (a : ℕ) : (band n a).card ≤ n^(a+1) := by
  have sub : band n a ⊆ Icc 1 (n^(a+1)) := by
    intro p hp
    obtain ⟨pr,_,le⟩ := mem_band.mp hp
    exact mem_Icc.mpr ⟨pr.pos,le⟩
  simpa using card_le_card sub

theorem unit_bound (hn : Rich n) {p : ℕ} (lo : n^70 ≤ p) : n^100 / p ≤ n^30 := by
  calc
    _ ≤ n^100 / n^70 := Nat.div_le_div_left lo (pow_pos hn.positive _)
    _ = _ := by
      rw [show (100:ℕ) = 70+30 by decide,pow_add,Nat.mul_div_cancel_left _ (pow_pos hn.positive _)]

structure Portfolio (n a : ℕ) (J I : Type) [Fintype J] [Fintype I] where
  u : J × I → ℕ
  inj : Function.Injective u
  range : ∀ i, u i ∈ band n a
  capacity : n^100 ≤ 9600 * ∑ i, n^100 / u i
  width : Fintype.card I = n^39
  heads : Fintype.card J ≤ n^36
  count : Fintype.card (J × I) ≤ n^75

theorem portfolio (hn : Rich n) (lo : 70 ≤ a) (hi : a+1 ≤ 75) :
    ∃ b : ℕ, 0 < b ∧ Nonempty (Portfolio n a (Fin b) (Fin (n^39))) := by
  let S := band n a
  let b := S.card / n^39
  have pw := pow_pos hn.positive 39
  have cp : n^39 ≤ S.card :=
    (hn.pow (by omega : 39 ≤ a-1)).trans (hn.primes a (by omega) hi)
  have size : S.card ≤ n^75 := (hn.card a).trans (hn.pow hi)
  have bb : b ≤ n^36 := by
    apply le_of_mul_le_mul_right _ pw
    rw [← pow_add]
    exact (Nat.div_mul_le_self _ _).trans size
  refine ⟨b,Nat.div_pos cp pw,?_⟩
  obtain ⟨T,inc,cnt⟩ := exists_subset_card_eq
    (show b * n^39 ≤ S.card from Nat.div_mul_le_self _ _)
  let f : (Fin b × Fin (n^39)) ≃ ↥T := Fintype.equivOfCardEq
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,cnt])
  let u := fun z => (f z).val
  have inj : Function.Injective u := Subtype.val_injective.comp f.injective
  refine ⟨⟨u,inj,fun i => inc (f i).property,?_,Fintype.card_fin _,
    by rwa [Fintype.card_fin],by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← cnt]
      exact (card_le_card inc).trans size⟩⟩
  have loss : (S \ T).card ≤ n^39 := by
    rw [card_sdiff_of_subset inc,cnt]
    have h := Nat.mod_lt S.card pw
    have e : b*n^39 + S.card%n^39 = S.card := by
      rw [mul_comm]
      exact Nat.div_add_mod _ _
    omega
  have lim : (∑ p ∈ S \ T, n^100 / p) ≤ n^69 := by
    have ht (p) (hp : p ∈ S \ T) : n^100 / p ≤ n^30 :=
      unit_bound hn ((hn.pow lo).trans (mem_band.mp (mem_sdiff.mp hp).1).2.1.le)
    have h := sum_le_card_nsmul _ _ _ ht
    rw [nsmul_eq_mul,Nat.cast_id] at h
    exact h.trans ((Nat.mul_le_mul_right _ loss).trans_eq (pow_add n 39 30).symm)
  have eq : ∑ i, n^100 / u i = ∑ p ∈ T, n^100/p :=
    (f.sum_comp fun p => n^100/p.val).trans (sum_coe_sort T _)
  rw [eq]
  have them : n^100 ≤ 4800 * ∑ p ∈ S, n^100/p :=
    hn.mass _ _ (by omega) hi (hn.pow (by omega))
  rw [← sum_sdiff inc] at them
  have small := hn.absorb hn.large (by decide : 69 < 100)
  omega

theorem vary {I : Type} (S : Finset I) (f : I → ℕ)
    (pos : ∀ i ∈ S, 0 < f i) (t : ℕ) (lo : S.card ≤ t) (hi : t ≤ ∑ i ∈ S, f i) :
    ∃ d : I → ℕ, (∀ i ∈ S, 0 < d i ∧ d i ≤ f i) ∧ ∑ i ∈ S, d i = t := by
  induction S using Finset.induction_on generalizing t with
  | empty => exact ⟨f,by simp, by simp only [sum_empty] at hi ⊢; omega⟩
  | @insert i S hn ih =>
    rw [card_insert_of_notMem hn] at lo
    rw [sum_insert hn] at hi
    let x := min (t-1) (∑ j ∈ S, f j)
    have ps (j) (hj : j ∈ S) := pos j (mem_insert_of_mem hj)
    have lb : S.card ≤ ∑ j ∈ S, f j := by
      simpa using (sum_le_sum (f:=fun _ => 1) (g:=f) ps)
    obtain ⟨d,hd,sd⟩ := ih ps x (le_min (by omega) lb) (min_le_right ..)
    let e j := if j = i then t-x else d j
    refine ⟨e,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hs
      · have := pos j (mem_insert_self ..)
        simp only [e,ite_true]
        unfold x
        omega
      have ne : j ≠ i := by rintro rfl; contradiction
      simpa [e,ne] using hd j hs
    · have es : ∑ j ∈ S, e j = x := by
        refine (sum_congr rfl fun j hj => ?_).trans sd
        have ne : j ≠ i := by rintro rfl; contradiction
        simp [e,ne]
      rw [sum_insert hn,es,show e i = t-x by simp [e]]
      exact Nat.sub_add_cancel ((min_le_left ..).trans (Nat.sub_le _ _))

end
end Erdos1189.Supply
