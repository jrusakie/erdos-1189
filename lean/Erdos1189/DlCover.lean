import Erdos1189.DlUpper

namespace Erdos1189.Dense.Dl
open Finset Low
open scoped Classical
noncomputable section

def family (n : ℕ) (M : Scope) (G : Goods) := base n M ∪ high G

variable {M S : Scope} {n N H t m p : ℕ} {G : Goods} {R : Loaded}

/-- Pair the copies one at a time. Only the integer labels have to be distinct. -/
theorem pair_marks (uniq : (G.map Prod.snd).Nodup) (eq : R.map Prod.fst = G.map Prod.fst) :
    ∃ x : ℕ → Word, ∀ r ∈ R, ∃ a ∈ G, a.1 = r.1 ∧ x a.2 = r.2 := by
  induction G using Multiset.induction_on generalizing R with
  | empty =>
    have er : R = 0 := by simpa using eq
    exact ⟨fun _ _ => 0,by simp [er]⟩
  | @cons a G ih =>
    rw [Multiset.map_cons,Multiset.nodup_cons] at uniq
    rw [Multiset.map_cons] at eq
    obtain ⟨r,hr,er,eq'⟩ := (Multiset.map_eq_cons _ _ _ _).mpr eq
    obtain ⟨x,hx⟩ := ih uniq.2 eq'
    refine ⟨fun m => if m = a.2 then r.2 else x m,?_⟩
    intro w hw
    rw [← Multiset.cons_erase hr] at hw
    rcases Multiset.mem_cons.mp hw with e|h
    · subst w
      exact ⟨a,Multiset.mem_cons_self ..,er.symm,ite_eq_left rfl⟩
    obtain ⟨b,hb,eb,he⟩ := hx w h
    have ne : b.2 ≠ a.2 := fun e => uniq.1 (Multiset.mem_map.mpr ⟨b,hb,e⟩)
    exact ⟨b,Multiset.mem_cons_of_mem hb,eb,(ite_eq_right ne).trans he⟩

theorem Setup.disjoint (s : Setup n M) (h : Fits n M (lowN n M) H G) :
    Disjoint (base n M) (high G) :=
  disjoint_left.mpr fun _ lo hi => (high_info h hi).2 (s.read lo)

theorem Setup.family_card (s : Setup n M) (h : Fits n M (lowN n M) H G) :
    (family n M G).card = (base n M).card + G.card := by
  rw [family,card_union_of_disjoint (s.disjoint h),high,Multiset.toFinset_card_of_nodup h.1,
    Multiset.card_map]

theorem Setup.limits (s : Setup n M) (h : Fits n M (lowN n M) H G) (hh : n^3 ≤ H)
    (ha : m ∈ family n M G) : m ≤ H := by
  rcases mem_union.mp ha with lo|hi
  · exact (s.legal lo).2.trans hh
  exact (high_info h hi).1.2

theorem Setup.cover (s : Setup n M) (h : Fits n M (lowN n M) H G)
    (hc : Critical (G.map Prod.fst)) : IsCoveringSet (family n M G) := by
  obtain ⟨R,le,cov⟩ := hc.1
  obtain ⟨x,hx⟩ := pair_marks h.1 (le_antisymm le (hc.2 R le cov))
  obtain ⟨c,center⟩ := centers n M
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

end
end Erdos1189.Dense.Dl
