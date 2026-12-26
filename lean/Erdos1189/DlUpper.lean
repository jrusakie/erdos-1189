import Erdos1189.DlCenter
import Mathlib.Data.Multiset.Filter

/-! CRT realization for a finite collection of prime supports.
The marking on a repeated support is attached to the individual label. -/
namespace Erdos1189.Dense.Dl
open Finset
open scoped Classical
noncomputable section

def high (G : Goods) := (G.map Prod.snd).toFinset
def coords (G : Goods) := G.toFinset.biUnion Prod.fst
def residue (z : ℤ) : Word := fun p => (z % (p : ℤ)).toNat

variable {M S : Scope} {n N H t m p : ℕ} {G : Goods} {z w : ℤ}

theorem mem_high : m ∈ high G ↔ ∃ r ∈ G, r.2 = m := by
  rw [high,Multiset.mem_toFinset,Multiset.mem_map]

theorem mem_coords {r : Scope × ℕ} (hr : r ∈ G) (hp : p ∈ r.1) : p ∈ coords G :=
  mem_biUnion.mpr ⟨r,Multiset.mem_toFinset.mpr hr,hp⟩

theorem coord_prime (h : Fits n M (lowN n M) H G) (hp : p ∈ coords G) :
    p.Prime ∧ p.Coprime (lowN n M) := by
  obtain ⟨r,hr,hp⟩ := mem_biUnion.mp hp
  have up := (h.2 r (Multiset.mem_toFinset.mp hr)).1
  have pr := (up.2 _ hp).1
  exact ⟨pr,pr.coprime_iff_not_dvd.mpr (upper_free up hp)⟩

theorem high_info (h : Fits n M (lowN n M) H G) (hm : m ∈ high G) :
    (1 < m ∧ m ≤ H) ∧ ¬ m ∣ lowN n M := by
  obtain ⟨r,hr,rfl⟩ := mem_high.mp hm
  obtain ⟨up,le,t,dt,eq⟩ := h.2 r hr
  obtain ⟨q,hq⟩ := up.1
  have d : q ∣ r.2 := by rw [eq]; exact (dvd_prod_of_mem id hq).trans (dvd_mul_right _ _)
  have pos : 0 < r.2 := by
    rw [eq]
    exact Nat.mul_pos (Finset.prod_pos fun i hi => (up.2 _ hi).1.pos)
      (Nat.pos_of_dvd_of_pos dt (Nat.pos_of_ne_zero (lowN_ne _ _)))
  exact ⟨⟨(up.2 q hq).1.one_lt.trans_le (Nat.le_of_dvd pos d),le⟩,
    fun dv => upper_free up hq (d.trans dv)⟩

theorem residue_valid (z : ℤ) : Valid (residue z) := by
  intro p hp
  have pos : 0 < (p : ℤ) := by exact_mod_cast hp
  exact (Int.toNat_lt (Int.emod_nonneg _ pos.ne')).mpr (Int.emod_lt_of_pos _ pos)

theorem residue_eq (he : z ≡ w [ZMOD p]) : residue z p = residue w p := congrArg Int.toNat he

theorem residue_mod (z : ℤ) (hp : 0 < p) : (residue z p : ℤ) ≡ z [ZMOD p] := by
  have nz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold residue
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nz)]
  exact Int.emod_emod _ _

theorem combine (h : Fits n M (lowN n M) H G) (z : ℤ) (x : Word) :
    ∃ w : ℤ, w ≡ z [ZMOD lowN n M] ∧ ∀ i ∈ coords G, w ≡ (x i : ℤ) [ZMOD i] := by
  obtain ⟨v,hv⟩ := Nat.chineseRemainderOfFinset x id (coords G)
    (fun i hi => (coord_prime h hi).1.ne_zero)
    (fun i hi j hj ne => (Nat.coprime_primes (coord_prime h hi).1 (coord_prime h hj).1).mpr ne)
  have hc : (lowN n M).Coprime (∏ i ∈ coords G, i) :=
    Nat.coprime_prod_right_iff.mpr fun i hi => (coord_prime h hi).2.symm
  obtain ⟨w,hw,hw'⟩ := Nat.chineseRemainder hc (residue z (lowN n M)) v
  exact ⟨w,(Int.natCast_modEq_iff.mpr hw).trans (residue_mod z
    (Nat.pos_of_ne_zero (lowN_ne _ _))), fun i hi => Int.natCast_modEq_iff.mpr
      ((hw'.of_dvd (dvd_prod_of_mem id hi)).trans (hv i hi))⟩

theorem combine_eq (h : Fits n M (lowN n M) H G) (z : ℤ) {x : Word} (hx : Valid x) :
    ∃ w : ℤ, w ≡ z [ZMOD lowN n M] ∧ ∀ i ∈ coords G, residue w i = x i := by
  obtain ⟨w,hw,hi⟩ := combine h z x
  refine ⟨w,hw,fun p hp => (residue_eq (hi p hp)).trans ?_⟩
  simp only [residue,← Int.natCast_mod,Nat.mod_eq_of_lt (hx p (coord_prime h hp).1.pos),
    Int.toNat_natCast]

theorem on_volume (hs : ∀ p ∈ S, Nat.Prime p) (hm : ∀ i ∈ S, z ≡ w [ZMOD i]) :
    z ≡ w [ZMOD volume S] := by
  induction S using Finset.induction_on with
  | empty => simp [volume,Int.modEq_iff_dvd]
  | @insert i S hi ih =>
    have pr := hs i (mem_insert_self ..)
    have h' : ∀ p ∈ S, Nat.Prime p := fun p hp => hs _ (mem_insert_of_mem hp)
    have co : i.Coprime (volume S) := Nat.coprime_prod_right_iff.mpr
      fun j hj => (Nat.coprime_primes pr (h' _ hj)).mpr (by rintro rfl; contradiction)
    rw [volume,prod_insert hi,Nat.cast_mul,← Int.modEq_and_modEq_iff_modEq_mul
      (by simpa only [Int.natAbs_natCast,volume] using co)]
    exact ⟨hm _ (mem_insert_self ..),ih h' fun _ he => hm _ (mem_insert_of_mem he)⟩

theorem on_label (up : Upper n M S) (ht : t ∣ lowN n M) (hz : z ≡ w [ZMOD lowN n M])
    (hm : ∀ i ∈ S, z ≡ w [ZMOD i]) : z ≡ w [ZMOD (volume S * t : ℕ)] := by
  have co : t.Coprime (volume S) := Nat.coprime_prod_right_iff.mpr
    fun i hi => ((up.2 i hi).1.coprime_iff_not_dvd.mpr
      (fun d => upper_free up hi (d.trans ht))).symm
  rw [Nat.cast_mul,← Int.modEq_and_modEq_iff_modEq_mul
    (by simpa only [Int.natAbs_natCast] using co.symm)]
  exact ⟨on_volume (fun p hp => (up.2 _ hp).1) hm,hz.of_dvd (by exact_mod_cast ht)⟩

end
end Erdos1189.Dense.Dl
