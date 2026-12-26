import Erdos1189.BinaryProbe

/-! Grow an unknown extreme configuration to a maximal region without
known short winners. Only insertions are needed, always the least one
that is not yet blocked. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B D U : Mask} {d e k x : ℕ} {P N : Collection}

def outside (U : Mask) (P : Collection) (A : Mask) :=
  (U \ A).filter fun d => ¬blockedBy P (insert d A)
def Extreme (U : Mask) (P : Collection) (D : Mask) :=
  D ⊆ U ∧ ¬blockedBy P D ∧ ∀ B ⊆ U, ¬blockedBy P B → Leads D B → B = D

theorem lower_block (a : Rim k U P A) (m : d ∈ A)
    (v : e ∈ U) (n : e ∉ A) (dv : e ∣ d) : blockedBy P (shift A d e) := by
  by_contra ng
  have o : OpenAt k U P (shift A d e) :=
    ⟨insert_subset v ((erase_subset _ _).trans a.1.1),(shift_card m n).trans a.1.2.1,ng⟩
  have r := a.2 _ o (shift_match n dv)
  exact n (r ▸ (show e ∈ shift A d e from mem_insert_self _ _))

theorem rim_grow (v : ∀ i ∈ U, 1 < i) (a : Rim k U P A) (h : (outside U P A).Nonempty) :
    Rim (k+1) U P (insert ((outside U P A).min' h) A) := by
  let d := (outside U P A).min' h
  obtain ⟨i,openD⟩ := mem_filter.mp (min'_mem _ h)
  obtain ⟨m,n⟩ := mem_sdiff.mp i
  have c : (insert d A).card = k+1 := by rw [card_insert_of_notMem n,a.1.2.1]
  refine ⟨⟨insert_subset m a.1.1,c,openD⟩,fun B o g => ?_⟩
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (o.2.1.trans c.symm).le
  intro u mu
  by_contra nu
  obtain ⟨e,eb,f,dv,s⟩ := g.lower_one mu nu
  have ok : ¬blockedBy P (shift (insert d A) u e) :=
    fun p => o.2.2 (p.trans s)
  have ne : e ∉ A := fun v => f (mem_insert_of_mem v)
  rcases mem_insert.mp mu with eq|uA
  · subst u
    rw [shift,erase_insert n] at ok
    have le : d ≤ e := min'_le (outside U P A) _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨o.1 eb,ne⟩,ok⟩)
    have de := le.antisymm (Nat.le_of_dvd (zero_lt_one.trans (v _ m)) dv)
    exact f (mem_insert.mpr (Or.inl de.symm))
  · have b := lower_block a uA (o.1 eb) ne dv
    have sub : shift A u e ⊆ shift (insert d A) u e :=
      insert_subset_insert _ (erase_subset_erase _ (subset_insert _ _))
    exact ok (b.trans (sub_leads sub))

theorem rim_stop (a : Rim k U P A) (h : ¬(outside U P A).Nonempty) :
    Extreme U P A := by
  refine ⟨a.1.1,a.1.2.2,fun B sub f g => ?_⟩
  have s : A ⊆ B := by
    intro u m
    by_contra n
    obtain ⟨e,eb,ne,dv,t⟩ := g.lower_one m n
    exact f ((lower_block a m (sub eb) ne dv).trans t)
  refine Subset.antisymm (fun {e} m => ?_) s
  by_contra n
  exact h ⟨e,mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub m,n⟩,fun b =>
    f (b.trans (sub_leads (insert_subset m s)))⟩⟩

def spread (U : Mask) (P : Collection) : ℕ → Mask → Mask
  | 0,A => A
  | f+1,A =>
    if h : (outside U P A).Nonempty then spread U P f (insert ((outside U P A).min' h) A)
    else A

theorem spread_ok (v : ∀ i ∈ U, 1 < i) (a : Rim k U P A) {f : ℕ} (big : U.card ≤ k+f) :
    A ⊆ spread U P f A ∧ Extreme U P (spread U P f A) := by
  induction f generalizing k A with
  | zero =>
    rw [spread]
    have c := a.1.2.1
    have e := eq_of_subset_of_card_le a.1.1 (by omega : U.card ≤ A.card)
    refine ⟨Subset.rfl,rim_stop a ?_⟩
    simp [outside,e]
  | succ f ih =>
    rw [spread]
    split
    · rename_i h
      obtain ⟨s,t⟩ := ih (rim_grow v a h) (by omega)
      exact ⟨(subset_insert _ _).trans s,t⟩
    · exact ⟨Subset.rfl,rim_stop a ‹_›⟩

end Erdos1189.Transport
