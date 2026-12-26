import Erdos1189.Bands
import Erdos1189.Packing

/-! A uniform supply of short distinct tags, with full reading of
the low period whenever the quota is large. -/
namespace Erdos1189.Supply
open Finset Low Box
open scoped Classical
noncomputable section

variable {n d : ℕ}

def pairs (n d : ℕ) := (band n 38).sigma fun p => Icc 1 (9600*d/p)
def tag (z : Σ _p : ℕ, ℕ) := z.1 * z.2
def stock (n d : ℕ) := (pairs n d).image tag

theorem data (hn : Rich n) (hd : d ≤ n^75) (z : Σ _p : ℕ, ℕ) (hz : z ∈ pairs n d) :
    Being (n^39) (tag z) z.1 ∧ tag z ≤ 9600*d := by
  obtain ⟨p,i⟩ := z
  obtain ⟨h,h'⟩ := mem_sigma.mp hz
  change p ∈ band n 38 at h
  change i ∈ Icc 1 (9600*d/p) at h'
  obtain ⟨pr,lo,hi⟩ := mem_band.mp h
  obtain ⟨ip,il⟩ := mem_Icc.mp h'
  have cost : p*i ≤ 9600*d := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le pr.pos).mp il
  have sm : i < p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    refine lt_of_le_of_lt (cost.trans (Nat.mul_le_mul hn.large hd)) ?_
    have e : n*n^75 = n^38*n^38 := by ring
    rw [e]
    exact Nat.mul_lt_mul_of_lt_of_lt lo lo
  exact ⟨⟨pr,0,i,by simpa using hi,ip,sm,by simp [tag]⟩,cost⟩

theorem stock_card (hn : Rich n) (hd : d ≤ n^75) (big : n^39 ≤ d) :
    d ≤ (stock n d).card := by
  have inj : Set.InjOn tag ↑(pairs n d) := by
    rintro ⟨p,i⟩ hi ⟨q,j⟩ hj eq
    have a := (data hn hd _ hi).1
    have b := (data hn hd _ hj).1
    have pe : p = q := by
      rw [eq] at a
      exact le_antisymm (largest b a.1 (first a)) (largest a b.1 (first b))
    subst q
    rw [Nat.mul_left_cancel a.1.pos (show p*i = p*j from eq)]
  rw [stock,card_image_iff.mpr inj,pairs,card_sigma]
  simp only [Nat.card_Icc,Nat.add_sub_cancel]
  have h := hn.mass 38 (9600*d) (by decide) (by decide) (big.trans (by omega))
  omega

theorem tags (hn : Rich n) (d : ℕ) (hd : d ≤ n^75) :
    ∃ T : Finset ℕ, T.card = d ∧
      (∀ t ∈ T, t ∣ clock (n^39) ∧ t ≤ 9600*d) ∧ (n^39 ≤ d → Icc 1 (n^39) ⊆ T) := by
  by_cases big : n^39 ≤ d
  · have cnt := (stock_card hn hd big).trans (card_le_card
      (subset_union_right (s₁:=Icc 1 (n^39))))
    obtain ⟨T,lo,hi,he⟩ := exists_subsuperset_card_eq subset_union_left
      (by rw [Nat.card_Icc,Nat.add_sub_cancel]; exact big) cnt
    refine ⟨T,he,fun t ht => ?_,fun _ => lo⟩
    rcases mem_union.mp (hi ht) with hl|hu
    · obtain ⟨pos,le⟩ := mem_Icc.mp hl
      exact ⟨ticks pos le,by omega⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨h₁,h₂⟩ := data hn hd _ hz
    exact ⟨reads (mem_base.mpr ⟨_,h₁⟩),h₂⟩
  refine ⟨Icc 1 d,by simp,fun t ht => ?_,fun h => (big h).elim⟩
  obtain ⟨pos,le⟩ := mem_Icc.mp ht
  exact ⟨ticks pos (le.trans (by omega)),by omega⟩

variable {V R : Type} [Fintype V] [Fintype R]

structure Fits (P : Plan V R) (n : ℕ) : Prop where
  shape : Separated P
  primes : Distinct P.size (n^39)
  quotas : ∀ r, P.quota r ≤ n^75
  cost : ∀ r, P.quota r * volume P.size (P.scope r) ≤ n^200
  reader : ∃ r, n^39 ≤ P.quota r

theorem transfer {P : Plan V R} (hn : Rich n) (fit : Fits P n) (cp : Critical P) :
    ∃ S, IsIrreducibleCoveringSet S ∧ S.card = (base (n^39)).card + total P ∧
      Low.base (n^39) ⊆ S ∧ ∀ m ∈ S, m ≤ 9600 * n^200 := by
  choose T hT lim all using fun r => tags hn _ (fit.quotas r)
  obtain ⟨s,hs⟩ := fit.reader
  let H : Packing P (n^39) :=
    ⟨fit.shape,fit.primes,T,hT,fun r t h => (lim r t h).1,fun t ht => ⟨s,all s hs ht⟩⟩
  have nn := hn.large
  have hL : 5 ≤ n^39 := (show 5 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)
  refine ⟨H.family,H.irreducible cp hL,H.count,subset_union_left,H.limit ?_ ?_⟩
  · rw [← pow_add]
    exact (Nat.pow_le_pow_right hn.positive (by decide : 39+39 ≤ 200)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  · intro r t ht
    exact (Nat.mul_le_mul_right _ (lim r t ht).2).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (fit.cost r))

end
end Erdos1189.Supply
