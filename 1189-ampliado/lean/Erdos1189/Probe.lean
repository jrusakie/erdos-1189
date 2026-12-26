import Erdos1189.Ranks

/-! Reconstruction, using only the arithmetic diagram. Standard
back-pointers also suffice. The secondary price selects an extreme
query, which bounds the number of placement tests. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B U : Mask} {d k z : ℕ} {P N : Collection}

theorem Leads.weight (h : Leads A B) (ok : ∀ a ∈ A, 1 < a) (c : A.card = B.card)
    (e : B ≠ A) : (∑ b ∈ B,b) < ∑ a ∈ A,a := by
  obtain ⟨f,inj,route⟩ := h.route
  have eq : A.image f = B := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun a ha => (route a ha).1)) ((card_image_of_injOn inj).trans c).ge
  have le (a) (ha : a ∈ A) := Nat.le_of_dvd (zero_lt_one.trans (ok _ ha)) (route _ ha).2
  rw [←eq,sum_image inj]
  refine sum_lt_sum le ?_
  by_contra! no
  apply e
  rw [←eq]
  exact (image_congr (show ∀ a ∈ A, f a = id a from
    fun a ha => (le a ha).antisymm (no a ha))).trans image_id

def Live (k z : ℕ) (U : Mask) (P N : Collection) :=
  ∃ s ∈ residual k U P N, s.2.1 ≤ z
instance probeLiveDecidable (k z U P N) : Decidable (Live k z U P N) := by unfold Live; infer_instance

def Wanted (k z : ℕ) (P N : Collection) (A : Mask) :=
  A.card = k ∧ ¬blockedBy P A ∧ ¬excludedBy N A ∧ (∑ a ∈ A,a) ≤ z

theorem live_iff :
    Live k z U P N ↔ ∃ A ⊆ U, Wanted k z P N A := by
  constructor
  · rintro ⟨s,m,l⟩
    obtain ⟨A,o,g,rfl⟩ := residual_sound m
    exact ⟨_,o.1,o.2.1,o.2.2,g,l⟩
  · rintro ⟨A,t,c,p,n,l⟩
    obtain ⟨s,m,b⟩ := residual_complete (U:=U) (P:=P) (k:=k) ⟨t,c,p⟩ n
    exact ⟨s,m,b.trans l⟩

def recover (k z : ℕ) (P N : Collection) : List ℕ → Mask → Mask
  | [], U => U
  | d :: l, U =>
    if Live k z (U.erase d) P N then recover k z P N l (U.erase d)
    else recover k z P N l U

theorem recover_ok {l : List ℕ} (h : Live k z U P N)
    (forced : ∀ A ⊆ U, Wanted k z P N A → ∀ d ∈ U, d ∉ l → d ∈ A) :
    recover k z P N l U ⊆ U ∧ Wanted k z P N (recover k z P N l U) := by
  induction l generalizing U with
  | nil =>
    obtain ⟨A,s,w⟩ := live_iff.mp h
    have e := Subset.antisymm s (fun {d} md => forced A s w d md (by simp))
    exact ⟨Subset.rfl,e ▸ w⟩
  | cons d l ih =>
    rw [recover]
    split
    · obtain ⟨s,w⟩ := ih ‹_› (fun A sub w a m na =>
        forced A (sub.trans (erase_subset _ _)) w a (mem_of_mem_erase m)
          (by simp only [List.mem_cons,not_or]; exact ⟨(mem_erase.mp m).1,na⟩))
      exact ⟨s.trans (erase_subset _ _),w⟩
    · rename_i no
      refine ih h (fun A sub w a m na => ?_)
      by_cases eq : a = d
      · subst a
        exact Classical.byContradiction fun n => no
          (live_iff.mpr ⟨A,subset_erase.mpr ⟨sub,n⟩,w⟩)
      · exact forced A sub w a m (by simp [eq,na])

def charges (k : ℕ) (U : Mask) (P N : Collection) : Mask :=
  (residual k U P N).image (fun s => s.2.1)

def probe (k : ℕ) (U : Mask) (P N : Collection) : Option Mask :=
  if h : (charges k U P N).Nonempty then
    some (recover k ((charges k U P N).min' h) P N (U.sort (· ≤ ·)) U)
  else none

theorem probe_none :
    probe k U P N = none ↔ Screen k U P N := by
  rw [← ranks_iff]
  unfold probe
  split
  · rename_i h
    obtain ⟨_,m⟩ := h
    obtain ⟨s,m,_⟩ := mem_image.mp m
    simp [ne_empty_of_mem m]
  · rename_i h
    simp only [charges,image_nonempty,not_nonempty_iff_eq_empty] at h
    simp [h]

theorem probe_ok (valid : ∀ a ∈ U, 1 < a) (hit : probe k U P N = some A) :
    Rim k U P A ∧ ¬excludedBy N A := by
  unfold probe at hit
  split at hit
  · rename_i h
    let z := (charges k U P N).min' h
    have live : Live k z U P N := by
      obtain ⟨s,m,e⟩ := mem_image.mp (min'_mem _ h)
      exact ⟨s,m,e.le⟩
    obtain ⟨s,w⟩ := recover_ok (l:=U.sort (· ≤ ·)) live
      (fun _ _ _ a ma n => False.elim (n (by simpa using ma)))
    rw [Option.some.inj hit] at s w
    obtain ⟨c,p,n,l⟩ := w
    refine ⟨⟨⟨s,c,p⟩,fun B o g => ?_⟩,n⟩
    by_contra ne
    obtain ⟨t,m,v⟩ := residual_complete o (fun e => n (g.excluded e))
    have low : z ≤ t.2.1 := min'_le (charges k U P N) _ (mem_image_of_mem _ m)
    have lt := g.weight (fun a ma => valid a (s ma)) (c.trans o.2.1.symm) ne
    exact lt.not_ge (l.trans (low.trans v))
  · contradiction

end Erdos1189.Transport
