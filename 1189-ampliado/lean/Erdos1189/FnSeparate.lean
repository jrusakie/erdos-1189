import Erdos1189.FnPairs

/-! Conflict removal for a single fixed deletion flag. At each step
one endpoint of a conflict is dispensable for the current hits. -/
namespace Erdos1189.Fixed
open Finset Grid

namespace Fn

variable {D H : Mask} {o : Option ℕ} {a : Grid.Choice} {d : ℕ}

theorem bypass (sol : Solves H (kept D o) a) (bad : d ∈ conflicts D a) :
    ∃ x : ℕ, 3 ≤ x ∧ (d = x ∨ 2*d = x) ∧
      ∀ z ∈ H, ∃ u ∈ kept D o, u ≠ x ∧ z % u = a u := by
  obtain ⟨hd,h3,_,eq⟩ := mem_filter.mp bad
  by_cases gone : o = some d
  · refine ⟨d,h3,.inl rfl,fun z hz => ?_⟩
    obtain ⟨u,hu,hit⟩ := sol z hz
    refine ⟨u,hu,?_,hit⟩
    rintro rfl
    exact (mem_filter.mp hu).2 gone
  refine ⟨2*d,by omega,.inr rfl,fun z hz => ?_⟩
  obtain ⟨u,hu,hit⟩ := sol z hz
  by_cases e : u = 2*d
  · subst u
    refine ⟨d,mem_filter.mpr ⟨hd,gone⟩,by omega,?_⟩
    rw [← hit,Nat.mod_mod_of_dvd _ (dvd_mul_left d 2)] at eq
    exact eq
  exact ⟨u,hu,e,hit⟩

theorem improve (ha : Regular D a) (sol : Solves H (kept D o) a)
    (bad : d ∈ conflicts D a) :
    ∃ b : Grid.Choice, Regular D b ∧ Solves H (kept D o) b ∧
      (conflicts D b).card < (conflicts D a).card := by
  obtain ⟨x,hx,touch,skip⟩ := bypass sol bad
  obtain ⟨r,hr,lo,hi⟩ := fresh (a (x/2)) (a (2*x) % x)
  refine ⟨mark a x r,mark_regular ha hx hr,?_,mark_smaller bad touch hr lo hi⟩
  intro z hz
  obtain ⟨u,hu,ne,hit⟩ := skip z hz
  exact ⟨u,hu,by simpa [mark,ne] using hit⟩

private theorem finish (n : ℕ) (ha : Regular D a) (sol : Solves H (kept D o) a)
    (lt : (conflicts D a).card < n) :
    ∃ b : Grid.Choice, Regular D b ∧ Solves H (kept D o) b ∧ separated D b := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    by_cases h : (conflicts D a).Nonempty
    · obtain ⟨d,bad⟩ := h
      obtain ⟨b,hb,sb,dec⟩ := improve ha sol bad
      exact ih hb sb (by omega)
    exact ⟨a,ha,sol,fun d hd h3 h₂ eq => h ⟨d,mem_filter.mpr ⟨hd,h3,h₂,eq⟩⟩⟩

end Fn

theorem separate_total {D H : Grid.Mask} {o : Option ℕ} (h : totalAnswer D H o) :
    ∃ a : Grid.Choice, Grid.Regular D a ∧ Grid.Solves H (kept D o) a ∧ separated D a := by
  obtain ⟨_,a,ha,sol⟩ := h
  exact Fn.finish _ ha sol (Nat.lt_succ_self _)

end Erdos1189.Fixed
