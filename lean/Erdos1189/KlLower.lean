import Erdos1189.KlHole

/-! CRT realization and necessity at each lower hole. The family of
lower labels now uses the growing marker set and the prime-specific
tags. The upper argument is the one in DlCover and DlRealize. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Low
open scoped Classical
noncomputable section

variable {M T : Scope} {n i p q j k r m : ℕ}

open Erdos1189.Dense.Dl (high high_info mem_high pair_marks combine residue residue_valid
  mem_coords on_label residue_mod Active viewed combine_eq residue_eq)

variable {G : Goods} {H : ℕ} {b : ℕ → ℤ} {z : ℤ}

def family (n : ℕ) (M : Scope) (G : Goods) := base n M ∪ high G

theorem Ready.disjoint (s : Ready n M) (h : Fits n M (lowN n M) H G) :
    Disjoint (base n M) (high G) :=
  disjoint_left.mpr fun _ lo hi => (high_info h hi).2 (s.read lo)

theorem Ready.family_card (s : Ready n M) (h : Fits n M (lowN n M) H G) :
    (family n M G).card = (base n M).card + G.card := by
  rw [family,card_union_of_disjoint (s.disjoint h),high,Multiset.toFinset_card_of_nodup h.1,
    Multiset.card_map]

theorem Ready.limits (s : Ready n M) (h : Fits n M (lowN n M) H G) (hh : n^3 ≤ H)
    (ha : m ∈ family n M G) : m ≤ H := by
  rcases mem_union.mp ha with lo|hi
  · exact (s.legal lo).2.trans hh
  exact (high_info h hi).1.2

theorem Ready.cover (s : Ready n M) (h : Fits n M (lowN n M) H G)
    (hc : Critical (G.map Prod.fst)) : IsCoveringSet (family n M G) := by
  obtain ⟨R,le,cov⟩ := hc.1
  obtain ⟨x,hx⟩ := pair_marks h.1 (le_antisymm le (hc.2 R le cov))
  obtain ⟨c,center⟩ := s.centers
  choose w hw ex using fun m => combine h 0 (x m)
  let b := fun m => if m ∈ base n M then (c m : ℤ) else w m
  refine ⟨?_,b,fun z => ?_⟩
  · intro m hm
    rcases mem_union.mp hm with lo|hi
    · exact (s.legal lo).1
    exact (high_info h hi).1.1
  by_cases miss : Miss (base n M) (fun m => (c m : ℤ)) z
  · obtain ⟨r,hr,ag⟩ := cov (residue z) (residue_valid z)
    obtain ⟨a,ha,sa,xa⟩ := hx r hr
    obtain ⟨up,_,t,dt,num⟩ := h.2 a ha
    have hi := mem_high.mpr (show ∃ r ∈ G, r.2 = a.2 from ⟨a,ha,rfl⟩)
    have out : a.2 ∉ base n M := fun lo => disjoint_left.mp (s.disjoint h) lo hi
    refine ⟨a.2,mem_union_right _ hi,?_⟩
    rw [show b a.2 = w a.2 from ite_eq_right out]
    have lift : z ≡ w a.2 [ZMOD (volume a.1 * t : ℕ)] := by
      apply on_label up dt ((s.missed center z miss).trans (hw a.2).symm)
      intro i hi'
      have ee : residue z i = x a.2 i := by rw [xa]; exact ag i (sa ▸ hi')
      exact (residue_mod z (up.2 _ hi').1.pos).symm.trans
        (by rw [ee]; exact (ex a.2 _ (mem_coords ha hi')).symm)
    exact lift.of_dvd (by exact_mod_cast dvd_of_eq num)
  unfold Miss at miss
  push Not at miss
  obtain ⟨m,hm,hit⟩ := miss
  exact ⟨m,mem_union_left _ hm,by simpa only [b,ite_eq_left hm] using hit⟩

theorem Ready.project (s : Ready n M) (h : Fits n M (lowN n M) H G)
    (sub : T ⊆ family n M G) (cov : ∀ w : ℤ, ∃ m ∈ T, w ≡ b m [ZMOD m])
    (hz : Miss (T ∩ base n M) b z) :
    Covers ((G.filter (Active (lowN n M) T b z)).map (viewed b)) := by
  intro x hx
  obtain ⟨w,hw,ex⟩ := combine_eq h z hx
  obtain ⟨m,hm,hit⟩ := cov w
  rcases mem_union.mp (sub hm) with lo|hi
  · exact (hz _ (mem_inter.mpr ⟨hm,lo⟩)
      ((hw.symm.of_dvd (by exact_mod_cast s.read lo)).trans hit)).elim
  obtain ⟨r,hr,rfl⟩ := mem_high.mp hi
  have act : Active (lowN n M) T b z r :=
    ⟨hm,fun d dn dr => (hw.symm.of_dvd (by exact_mod_cast dn)).trans
      (hit.of_dvd (by exact_mod_cast dr))⟩
  refine ⟨viewed b r,Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr ⟨hr,act⟩),?_⟩
  intro i hi'
  obtain ⟨t,_,e⟩ := (h.2 r hr).2.2
  have dvd : i ∣ r.2 := by rw [e]; exact (dvd_prod_of_mem id hi').trans (dvd_mul_right _ _)
  exact (ex i (mem_coords hr hi')).symm.trans (residue_eq (hit.of_dvd (by exact_mod_cast dvd)))

theorem Ready.saturation (s : Ready n M) (h : Fits n M (lowN n M) H G)
    (need : Needs (G.map Prod.fst)) (sub : T ⊆ family n M G)
    (cov : ∀ w : ℤ, ∃ m ∈ T, w ≡ b m [ZMOD m]) (hz : Miss (T ∩ base n M) b z) :
    ∀ r ∈ G, Active (lowN n M) T b z r := by
  let A := G.filter (Active (lowN n M) T b z)
  have incl : A ≤ G := Multiset.filter_le _ _
  have pr : (A.map (viewed b)).map Prod.fst = A.map Prod.fst := Multiset.map_map _ _ _
  have le : (A.map (viewed b)).map Prod.fst ≤ G.map Prod.fst := by
    rw [pr]
    exact Multiset.map_le_map incl
  have he := Multiset.card_le_card (need _ le (s.project h sub cov hz))
  rw [pr,Multiset.card_map,Multiset.card_map] at he
  exact Multiset.filter_eq_self.mp (Multiset.eq_of_le_of_card_le incl he)

theorem Ready.irreducible (s : Ready n M) (h : Fits n M (lowN n M) H G)
    (readers : ReadsLow (lowN n M) G) (hc : Critical (G.map Prod.fst)) :
    IsIrreducibleCoveringSet (family n M G) := by
  refine ⟨s.cover h hc,fun T sub cover => ?_⟩
  obtain ⟨b,cov⟩ := cover.2
  have sat {z} (hz : Miss (T ∩ base n M) b z) := s.saturation h hc.2 sub.1 cov hz
  have inc : T ∩ base n M ⊆ base n M := inter_subset_right
  have lo : T ∩ base n M = base n M := by
    apply s.complete (a:=b) inc
    intro x y hx hy
    rw [Int.modEq_iff_dvd,Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    obtain ⟨r,hr,dp⟩ := readers p hp e hd
    exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp
      (((sat hx r hr).2 _ hd dp).trans ((sat hy r hr).2 _ hd dp).symm))
  obtain ⟨z,hz⟩ := s.hole inc b
  apply sub.2
  intro m hm
  rcases mem_union.mp hm with hb|hi
  · exact (mem_inter.mp (show m ∈ T ∩ base n M by rwa [lo])).1
  obtain ⟨r,hr,rfl⟩ := mem_high.mp hi
  exact (sat hz r hr).1


theorem Ready.transfer (s : Ready n M) : Lower n M := by
  refine ⟨(base n M).card,card_le n M,?_⟩
  intro H hh G h hr hc
  exact ⟨family n M G,s.irreducible h hr hc,s.family_card h,fun _ ha => s.limits h hh ha⟩

theorem lower_supply : ∀ᶠ D : ℕ in atTop, ∀ n : ℕ, 2^(D^1000) ≤ n →
    ∀ M : Scope, Zone D M → Lower n M := by
  filter_upwards [ready] with D r
  exact fun n hn M hm => (r n hn M hm).transfer

end
end Erdos1189.Dense.Kl
