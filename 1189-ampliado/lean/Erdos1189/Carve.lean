import Erdos1189.LogSaving
/-! An alternative disjoint partition with two-way matching queries.
A successful injection is split at an undecided label of its image. -/
namespace Erdos1189.Transport.Split
open Finset Grid Direct Tiling
variable {A B C D G M R U T S H V Y J K : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

abbrev Rect := Mask × Mask
variable {a₁ a₂ : Rect}

def evades (G R D : Mask) := witness G D \ R

theorem pivot_valid (g : yes G D = true) (t : a ∈ evades G R D) :
    a ∈ D ∧ a ∉ R ∧ ∃ q ∈ G, a ∣ q := by
  obtain ⟨m,n⟩ := mem_sdiff.mp t
  obtain ⟨s,e,h⟩ := witness_ok g
  have v := h G (mem_powerset.mpr Subset.rfl)
  have f : lower G (witness G D) = witness G D :=
    eq_of_subset_of_card_le (filter_subset _ _) (e.le.trans v)
  have y : a ∈ lower G (witness G D) := f.symm ▸ m
  exact ⟨s m,n,(mem_lower.mp y).2⟩

theorem pivot_exists (g : yes G D = true) (n : ¬Leads G R) :
    (evades G R D).Nonempty := by
  obtain ⟨_,_,u⟩ := witness_ok g
  obtain ⟨d,m,t⟩ := not_subset.mp (show ¬witness G D ⊆ R from
    fun s => n (u.trans (sub_leads s)))
  exact ⟨d,mem_sdiff.mpr ⟨m,t⟩⟩

def carve (k : ℕ) (G : Mask) : ℕ → Mask → Mask → Finset Rect
  | 0,_,_ => ∅
  | n+1,R,D =>
    if valid k R D then
      if yes G D then
        if yes G R then ∅
        else
          if v : (evades G R D).Nonempty then
            let d := (evades G R D).min' v
            carve k G n (insert d R) D ∪ carve k G n R (D.erase d)
          else ∅
      else {(R,D)}
    else ∅

theorem carve_sound (t : a₁ ∈ carve k G n R D) :
    valid k a₁.1 a₁.2 ∧ R ⊆ a₁.1 ∧ a₁.2 ⊆ D ∧ ¬Leads G a₁.2 := by
  induction n generalizing D R with
  | zero => simp [carve] at t
  | succ n ih =>
    rw [carve] at t
    split at t
    next v =>
      split at t
      · split at t
        · simp at t
        · split at t
          · rcases mem_union.mp t with p|p
            · obtain ⟨q,s,l,d⟩ := ih p
              exact ⟨q,(subset_insert _ _).trans s,l,d⟩
            · obtain ⟨q,s,l,d⟩ := ih p
              exact ⟨q,s,l.trans (erase_subset _ _),d⟩
          · simp at t
      next l =>
        obtain rfl := mem_singleton.mp t
        exact ⟨v,Subset.rfl,Subset.rfl,fun u => l (yes_iff.mpr u)⟩
    · simp at t

theorem carve_disjoint (p : a₁ ∈ carve k G n R D) (q : a₂ ∈ carve k G n R D)
    (u : a₁.1 ⊆ A) (v : A ⊆ a₁.2) (s : a₂.1 ⊆ A) (t : A ⊆ a₂.2) : a₁ = a₂ := by
  induction n generalizing D R with
  | zero => simp [carve] at p
  | succ n ih =>
    rw [carve] at p q
    split at p <;> rename_i z
    · rw [ite_eq_left z] at q
      split at p <;> rename_i m
      · rw [ite_eq_left m] at q
        split at p
        · simp at p
        next g =>
          rw [ite_eq_right g] at q
          split at p
          next l =>
            rw [dite_eq_left l] at q
            rcases mem_union.mp p with h|h <;> rcases mem_union.mp q with r|r
            · exact ih h r
            · exact ((mem_erase.mp ((carve_sound r).2.2.1
                (t (u ((carve_sound h).2.1 (mem_insert_self _ _)))))).1 rfl).elim
            · exact ((mem_erase.mp ((carve_sound h).2.2.1
                (v (s ((carve_sound r).2.1 (mem_insert_self _ _)))))).1 rfl).elim
            · exact ih h r
          · simp at p
      · rw [ite_eq_right m] at q
        exact (mem_singleton.mp p).trans (mem_singleton.mp q).symm
    · simp at p


theorem carve_complete (w : (D \ R).card < n) (t : R ⊆ A) (s : A ⊆ D)
    (c : A.card = k) (f : ¬Leads G A) :
    ∃ B ∈ carve k G n R D, B.1 ⊆ A ∧ A ⊆ B.2 := by
  induction n generalizing D R with
  | zero => omega
  | succ n ih =>
    have v : valid k R D := ⟨t.trans s,(card_le_card t).trans c.le,c.ge.trans (card_le_card s)⟩
    rw [carve,ite_eq_left v]
    split
    next m =>
      have r : ¬Leads G R := fun u => f (u.trans (sub_leads t))
      have z := pivot_exists m r
      rw [ite_eq_right (fun u => r (yes_iff.mp u)),dite_eq_left z]
      let d := (evades G R D).min' z
      obtain ⟨a,b,_⟩ := pivot_valid m (min'_mem _ z)
      have q : ((D \ R).erase d).card < n :=
        lt_of_lt_of_le (card_erase_lt_of_mem (mem_sdiff.mpr ⟨a,b⟩)) (Nat.le_of_lt_succ w)
      by_cases h : d ∈ A
      · have e : D \ insert d R = (D \ R).erase d := by
          ext x
          simp only [mem_sdiff,mem_insert,mem_erase]
          tauto
        obtain ⟨B,h₁,h₂⟩ := ih (e.symm ▸ q) (insert_subset h t) s
        exact ⟨B,mem_union_left _ h₁,h₂⟩
      · have e : D.erase d \ R = (D \ R).erase d := by
          ext x
          simp only [mem_sdiff,mem_erase]
          tauto
        obtain ⟨B,h₁,h₂⟩ := ih (e.symm ▸ q) t (subset_erase.mpr ⟨s,h⟩)
        exact ⟨B,mem_union_right _ h₁,h₂⟩
    · exact ⟨(R,D),mem_singleton_self _,t,s⟩

def zones (k : ℕ) (G R D : Mask) := carve k G (D.card+1) R D

theorem zone_full (c : A.card = k) (t : R ⊆ A) (s : A ⊆ D) (f : ¬Leads G A) :
    ∃ B ∈ zones k G R D, B.1 ⊆ A ∧ A ⊆ B.2 :=
  carve_complete (Nat.lt_succ_of_le (card_le_card sdiff_subset)) t s c f

theorem zone_inside (b : a₁ ∈ zones k G R D) : a₁.2 ⊆ D := (carve_sound b).2.2.1

theorem zone_tight (l : Leads G D) (b : a₁ ∈ zones k G R D) : a₁.2 ⊂ D :=
  ⟨zone_inside b,fun t => (carve_sound b).2.2.2 (l.trans (sub_leads t))⟩

end Erdos1189.Transport.Split
