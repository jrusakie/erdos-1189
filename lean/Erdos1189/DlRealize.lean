import Erdos1189.DlCover

/-! A cover of any subfamily induces an upper cover over each lower
hole. Full multiplicity forces every upper label at each such hole. -/
namespace Erdos1189.Dense
open Finset Filter Low
open scoped Classical
noncomputable section

namespace Dl
variable {M T : Scope} {n N H : ℕ} {G : Goods} {b : ℕ → ℤ} {z : ℤ}

def Active (N : ℕ) (T : Scope) (b : ℕ → ℤ) (z : ℤ) (r : Scope × ℕ) :=
  r.2 ∈ T ∧ ∀ d : ℕ, d ∣ N → d ∣ r.2 → z ≡ b r.2 [ZMOD d]

def viewed (b : ℕ → ℤ) (r : Scope × ℕ) := (r.1,residue (b r.2))

theorem Setup.project (s : Setup n M) (h : Fits n M (lowN n M) H G)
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

theorem Setup.saturation (s : Setup n M) (h : Fits n M (lowN n M) H G)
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

theorem Setup.irreducible (s : Setup n M) (h : Fits n M (lowN n M) H G)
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

end Dl

theorem dense_realize {M : Scope} (hm : ∀ p ∈ M, Nat.Prime p) (h2 : 2 ∉ M) :
    ∀ᶠ n : ℕ in atTop, ∃ b : ℕ, b ≤ n^2 ∧ ∀ H : ℕ, n^3 ≤ H → ∀ G : Goods,
      Fits n M (lowN n M) H G → ReadsLow (lowN n M) G → Critical (G.map Prod.fst) →
      ∃ A, IsIrreducibleCoveringSet A ∧ A.card = b + G.card ∧ ∀ a ∈ A, a ≤ H := by
  filter_upwards [Dl.eventually_setup hm h2] with n s
  refine ⟨(Dl.base n M).card,Dl.card_le n M,?_⟩
  intro H hh G h hr hc
  exact ⟨Dl.family n M G,s.irreducible h hr hc,s.family_card h,fun _ ha => s.limits h hh ha⟩

end
end Erdos1189.Dense
