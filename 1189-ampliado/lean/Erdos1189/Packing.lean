import Erdos1189.Coordinates

/-! Arithmetic realization with distinct moduli. -/
namespace Erdos1189.Box
open Finset Low
open scoped Classical
noncomputable section

variable {V R : Type} {L : ℕ} {P : Plan V R}

structure Packing (P : Plan V R) (L : ℕ) where
  shape : Separated P
  primes : Distinct P.size L
  tags : R → Finset ℕ
  counts : ∀ r, (tags r).card = P.quota r
  low : ∀ r, ∀ t ∈ tags r, t ∣ clock L
  reader : ∀ t ∈ Icc 1 L, ∃ r, t ∈ tags r

def code (P : Plan V R) (r : R) (t : ℕ) := t * volume P.size (P.scope r)

namespace Packing
variable (H : Packing P L)

abbrev Label := Σ r, ↥(H.tags r)
def number (a : H.Label) := code P a.1 a.2.val

theorem number_inj : Function.Injective H.number := by
  rintro ⟨r,t⟩ ⟨s,u⟩ he
  change code P r t.val = code P s u.val at he
  have eq : r = s := by
    apply H.shape.inj
    ext i
    rw [← H.primes.split (H.low r _ t.property),← H.primes.split (H.low s _ u.property)]
    exact iff_of_eq (congrArg (fun m => P.size i ∣ m) he)
  subst s
  exact congrArg (Sigma.mk r) (Subtype.ext
    (Nat.eq_of_mul_eq_mul_right (H.primes.volume_pos _) he))

theorem number_out (a : H.Label) : ¬ H.number a ∣ clock L := by
  intro hd
  obtain ⟨i,hi⟩ := H.shape.live a.1
  exact H.primes.low i (((H.primes.split (H.low a.1 _ a.2.property) i).mpr hi).trans hd)

theorem number_big (a : H.Label) : 1 < H.number a := by
  obtain ⟨i,hi⟩ := H.shape.live a.1
  have ht := Nat.pos_of_dvd_of_pos (H.low a.1 _ a.2.property) (Nat.pos_of_ne_zero (clock_ne _))
  exact (H.primes.prime i).two_le.trans (Nat.le_of_dvd
    (Nat.mul_pos ht (H.primes.volume_pos _)) ((H.primes.split (H.low _ _ a.2.property) i).mpr hi))

variable [Fintype R]
def high := univ.image H.number
def family := base L ∪ H.high

theorem mem_high (a : H.Label) : H.number a ∈ H.high := mem_image_of_mem _ (mem_univ a)
theorem outside : Disjoint (base L) H.high := by
  apply disjoint_left.mpr
  intro m hm he
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  exact H.number_out a (reads hm)

theorem legal : ∀ m ∈ H.family, 1 < m := by
  intro m hm
  rcases mem_union.mp hm with h|h
  · exact (bounds h).1
  · obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact H.number_big a

theorem count : H.family.card = (base L).card + total P := by
  rw [family,card_union_of_disjoint H.outside,high,card_image_of_injective _ H.number_inj,
    card_univ,Fintype.card_sigma]
  simp only [Fintype.card_coe,H.counts,total]

theorem limit {X : ℕ} (lx : L*L ≤ X)
    (hx : ∀ r, ∀ t ∈ H.tags r, code P r t ≤ X) :
    ∀ m ∈ H.family, m ≤ X := by
  intro m hm
  rcases mem_union.mp hm with h|h
  · exact (bounds h).2.trans lx
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  exact hx _ _ a.2.property

variable [Fintype V]

theorem positive (cp : Critical P) : IsCoveringSet H.family := by
  obtain ⟨M,wm,cm⟩ := cp.1
  let f (r : R) : ↥(H.tags r) ≃ ↥(M r) := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe,Fintype.card_coe,H.counts,cp.2 M wm cm])
  choose w hw ha using fun a : H.Label => H.primes.combine 0 (f a.1 a.2).val
  let b := Function.extend H.number w (fun m => (center L m : ℤ))
  have bl (m) (hm : m ∈ base L) : b m = center L m := by
    have ne : ¬ ∃ a, H.number a = m := by
      rintro ⟨a,rfl⟩
      exact H.number_out a (reads hm)
    simp [b,ne]
  refine ⟨H.legal,b,fun z => ?_⟩
  by_cases miss : Miss (base L) (fun m => ↑(center L m)) z
  · obtain ⟨r,x,hx,ag⟩ := cm (decode P.size z) (H.primes.valid z)
    obtain ⟨t,ht⟩ := (f r).surjective ⟨x,hx⟩
    let a : H.Label := ⟨r,t⟩
    refine ⟨H.number a,mem_union_right _ (H.mem_high a),?_⟩
    unfold b
    rw [H.number_inj.extend_apply]
    apply H.primes.encode (H.low r _ t.property)
    · exact ((low_int z miss).trans (hw a).symm).of_dvd (by exact_mod_cast H.low _ _ t.property)
    intro i hi
    have hi' : decode P.size z i = (f a.1 a.2).val i := by
      change decode P.size z i = (f r t).val i
      rw [ht]
      exact ag i hi
    exact (H.primes.decode_mod z i).symm.trans (by rw [hi']; exact (ha a i).symm)
  unfold Miss at miss
  push Not at miss
  obtain ⟨m,hm,hit⟩ := miss
  exact ⟨m,mem_union_left _ hm,by rwa [bl _ hm]⟩


def awake (S : Finset ℕ) (b : ℕ → ℤ) (z : ℤ) (r : R) :=
  (H.tags r).filter fun t => code P r t ∈ S ∧ z ≡ b (code P r t) [ZMOD t]

def projected (S : Finset ℕ) (b : ℕ → ℤ) (z : ℤ) : Marks V R :=
  fun r => (H.awake S b z r).image fun t => decode P.size (b (code P r t))

/-- A new placement on any putative subcover projects at *every*
low hole. Projection consumes no more than the active labels. -/
theorem saturation (need : Needs P) {S : Finset ℕ} (sub : S ⊆ H.family)
    {b : ℕ → ℤ} (cov : ∀ w : ℤ, ∃ m ∈ S, w ≡ b m [ZMOD m])
    {z : ℤ} (hz : Miss (S ∩ base L) b z) :
    ∀ r, ∀ t ∈ H.tags r, code P r t ∈ S ∧ z ≡ b (code P r t) [ZMOD t] := by
  let M := H.projected S b z
  have sm (r : R) : (M r).card ≤ (H.awake S b z r).card := card_image_le
  have wm : Within P M := fun r => (sm r).trans
    ((card_le_card (filter_subset _ _)).trans_eq (H.counts r))
  have cm : Covers P M := by
    intro x hx
    obtain ⟨w,hw,ex⟩ := H.primes.realize z x hx
    obtain ⟨m,hm,hit⟩ := cov w
    rcases mem_union.mp (sub hm) with lo|hg
    · exact (hz _ (mem_inter.mpr ⟨hm,lo⟩)
        ((hw.symm.of_dvd (by exact_mod_cast reads lo)).trans hit)).elim
    obtain ⟨a,_,rfl⟩ := mem_image.mp hg
    have wt : z ≡ b (H.number a) [ZMOD a.2.val] :=
      (hw.symm.of_dvd (by exact_mod_cast H.low _ _ a.2.property)).trans
        (hit.of_dvd (by exact_mod_cast (dvd_mul_right a.2.val (volume P.size (P.scope a.1)))))
    refine ⟨a.1,_,mem_image.mpr ⟨a.2.val,mem_filter.mpr ⟨a.2.property,hm,wt⟩,rfl⟩,?_⟩
    intro i hi
    have dvd : P.size i ∣ H.number a := (H.primes.split (H.low _ _ a.2.property) i).mpr hi
    rw [← ex]
    exact decode_eq (hit.of_dvd (by exact_mod_cast dvd))
  intro r t ht
  have he : H.awake S b z r = H.tags r := eq_of_subset_of_card_le (filter_subset _ _)
    ((H.counts r).le.trans ((need M wm cm r).symm.le.trans (sm r)))
  exact (mem_filter.mp (show t ∈ H.awake S b z r from he.symm ▸ ht)).2

theorem irreducible (cp : Critical P) (hL : 5 ≤ L) :
    IsIrreducibleCoveringSet H.family := by
  refine ⟨H.positive cp,fun S hS hc => ?_⟩
  obtain ⟨b,hb⟩ := hc.2
  have sat {z} (hz : Miss (S ∩ base L) b z) := H.saturation cp.2 hS.1 hb hz
  have sub : S ∩ base L ⊆ base L := inter_subset_right
  have loweq : S ∩ base L = base L := by
    apply Low.complete (a:=b) hL sub
    intro x y hx hy
    apply all_ticks
    intro t ht
    obtain ⟨r,hr⟩ := H.reader t ht
    exact (sat hx r t hr).2.trans (sat hy r t hr).2.symm
  obtain ⟨z,hz⟩ := hole sub b
  apply hS.2
  intro m hm
  rcases mem_union.mp hm with lo|hg
  · exact (mem_inter.mp (show m ∈ S ∩ base L by rwa [loweq])).1
  obtain ⟨a,_,rfl⟩ := mem_image.mp hg
  exact (sat hz _ _ a.2.property).1

end Packing
end
end Erdos1189.Box
