import Erdos1189.Rectangles
/-! Product change of basis. The dimension in a coordinate is r+1. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

def Base (u : List ℕ) (r : ℕ) (b : Index) :=
  b.support ⊆ u.toFinset ∧ ∀ i ∈ u, b i ≤ r

def Side (u : List ℕ) (r : ℕ) (a : ℕ → ℕ) :=
  ∀ i ∈ u, 0 < a i ∧ a i ≤ r+1

def Flat (f : Index → ℚ) (u : List ℕ) (r : ℕ) :=
  ∀ b, Base u r b → close f u b = 0

def Long (f : Index → ℚ) (u : List ℕ) (r : ℕ) :=
  ∀ a, Side u r a → far f a u 0 = 0

theorem base_cons (t : i ∉ u) :
    Base (i::u) r b ↔ ∃ c, Base u r c ∧ ∃ n ≤ r, b = c + step i n := by
  constructor
  · rintro ⟨s,e⟩
    rw [List.toFinset_cons] at s
    refine ⟨b.erase i,⟨?_,?_⟩,b i,e i List.mem_cons_self,(Finsupp.erase_add_single ..).symm⟩
    · rw [Finsupp.support_erase]
      exact (erase_subset_erase _ s).trans (by rw [erase_insert (by simpa using t)])
    · intro j m
      rw [Finsupp.erase_apply,ite_eq_right (show j ≠ i from fun v => t (v ▸ m))]
      exact e _ (List.mem_cons_of_mem _ m)
  · rintro ⟨c,⟨s,e⟩,n,q,rfl⟩
    constructor
    · rw [List.toFinset_cons,plus_support]
      apply union_subset (s.trans (subset_insert ..))
      by_cases w : n = 0
      · simp [w,step]
      rw [step_support (Nat.pos_of_ne_zero w)]
      exact singleton_subset_iff.mpr (mem_insert_self ..)
    · intro j m
      rw [Finsupp.add_apply]
      rcases List.mem_cons.mp m with rfl|a
      · have y : j ∉ c.support := fun z => t (List.mem_toFinset.mp (s z))
        rwa [step_at,Finsupp.notMem_support_iff.mp y,zero_add]
      rw [step_off (show i ≠ j from fun y => t (y.symm ▸ a)),add_zero]
      exact e _ a

def contracted (f : Index → ℚ) (i m : ℕ) (e : Index) :=
  f e + flip m * f (e + step i m)

theorem at_lower (t : i ∉ u) :
    Flat f (i::u) r ↔ ∀ m, 0 < m → m ≤ r+1 → Flat (contracted f i m) u r := by
  have eq (b : Index) (n : ℕ) :
      close f (i::u) (b+step i n) =
        close f u (b+step i n) + close f u (b+step i (n+1)) := by
    rw [close,add_assoc,step,step,step,←Finsupp.single_add]
  have change (b : Index) (m : ℕ) :
      close (contracted f i m) u b =
        close f u (b+step i 0) + flip m * close f u (b+step i m) := by
    unfold contracted
    rw [close_add,close_move]
    simp [step]
  constructor
  · intro h m p q b e
    rw [change]
    exact (endpoints (fun n => close f u (b+step i n)) r).mp
      (fun n g => (eq b n).symm.trans (h _ ((base_cons t).mpr ⟨b,e,n,g,rfl⟩))) m p q
  · intro h c d
    obtain ⟨b,e,n,g,rfl⟩ := (base_cons t).mp d
    rw [eq]
    exact (endpoints (fun n => close f u (b+step i n)) r).mpr
      (fun m p q => (change b m).symm.trans (h m p q b e)) n g

theorem at_long (t : i ∉ u) :
    Long f (i::u) r ↔ ∀ m, 0 < m → m ≤ r+1 → Long (contracted f i m) u r := by
  have eq (a : ℕ → ℕ) :
      far f a (i::u) 0 = far (contracted f i (a i)) a u 0 := by
    unfold contracted
    rw [far_add,far_move,far]
  constructor
  · intro h m p q a y
    let g := Function.update a i m
    have e : ∀ j ∈ u, a j = g j := fun j v =>
      (Function.update_of_ne (show j ≠ i from fun b => t (b ▸ v)) _ _).symm
    have l : g i = m := Function.update_self ..
    have z : Side (i::u) r g := by
      intro j v
      rcases List.mem_cons.mp v with rfl|v
      · rw [l]; exact ⟨p,q⟩
      rw [←e j v]; exact y _ v
    rw [far_congr e,←l,←eq]
    exact h g z
  · intro h a y
    rw [eq]
    have w := y i List.mem_cons_self
    exact h _ w.1 w.2 _ (fun j v => y j (List.mem_cons_of_mem _ v))

theorem flat_iff (d : u.Nodup) : Flat f u r ↔ Long f u r := by
  induction u generalizing f with
  | nil =>
    have e : Base [] r 0 := by simp [Base]
    exact ⟨fun h _ _ => h _ e,fun h b a => by
      have q : b = 0 := by simpa using a.1
      subst b
      exact h (fun _ => 1) (by simp [Side])⟩
  | cons i u ih =>
    obtain ⟨t,g⟩ := List.nodup_cons.mp d
    rw [at_lower t,at_long t]
    exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ih g
end
end Erdos1189.Pattern
