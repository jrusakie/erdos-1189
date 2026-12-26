import Erdos1189.OrbitContract
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Each mark requires at most one label's worth of contractions.
Test a candidate by first eliminating all subsequent labels. -/

def choices (u : List ℕ) (ξ : ℂ) (S : Mask) (w : List ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  (range i).filter fun t =>
    evaluate u ξ (forget (completeLine u) w) S (vary i a t) = 1

def next (u : List ℕ) (ξ : ℂ) (S : Mask) (w : List ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  let D := choices u ξ S w a i
  if e : D.Nonempty then D.min' e else 0

def fill (u : List ℕ) (ξ : ℂ) (S : Mask) : List ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | [],a => a
  | i::w,a => fill u ξ S w (vary i a (next u ξ S w a i))

def marking (u : List ℕ) (ξ : ℂ) (S : Mask) := fill u ξ S u (fun _ => 0)

def realizes (S : Mask) (a : ℕ → ℕ) :=
  ∀ z : ℤ, ∃ i ∈ S, z ≡ (a i : ℤ) [ZMOD i]

theorem next_ok (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup)
    (v : legal u) (s : S ⊆ u.toFinset) (f : w.toFinset ⊆ u.toFinset) (n : w.Nodup)
    (q : i ∉ w) (g : ∀ j ∈ w, a j = 0)
    (h : ∃ t ∈ range i, extension S u.toFinset w (vary i a t)) :
    next u ξ S w a i < i ∧ extension S u.toFinset w (vary i a (next u ξ S w a i)) := by
  have b (t : ℕ) : t ∈ choices u ξ S w a i ↔
      t ∈ range i ∧ extension S u.toFinset w (vary i a t) := by
    have e : ∀ j ∈ w, vary i a t j = 0 := by
      intro j m
      have l : j ≠ i := fun y => q (y ▸ m)
      simp [vary,g _ m,l]
    rw [choices,mem_filter,evaluation d,forget_value η d v s f n e]
    unfold flag
    split <;> simp_all
  obtain ⟨t,m,y⟩ := h
  have e : (choices u ξ S w a i).Nonempty := ⟨t,(b t).mpr ⟨m,y⟩⟩
  have j := (b _).mp (min'_mem _ e)
  simpa only [next,dite_eq_left e,mem_range] using j

theorem filled (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup)
    (v : legal u) (s : S ⊆ u.toFinset) (f : w.toFinset ⊆ u.toFinset) (n : w.Nodup)
    (g : ∀ j ∈ w, a j = 0) (b : ∀ j ∈ u, a j < j) (h : extension S u.toFinset w a) :
    covers S (fill u ξ S w a) ∧ ∀ j ∈ u, fill u ξ S w a j < j := by
  induction w generalizing a with
  | nil => exact ⟨(no_extension s).mp h,b⟩
  | cons i w ih =>
    rw [List.toFinset_cons,insert_subset_iff] at f
    obtain ⟨q,r⟩ := List.nodup_cons.mp n
    have z := g _ List.mem_cons_self
    have t : ∀ j ∈ w, a j = 0 := fun _ m => g _ (List.mem_cons_of_mem _ m)
    obtain ⟨l,p⟩ := next_ok η d v s f.2 r q t ((grow f.1 q z).mpr h)
    rw [fill]
    refine ih f.2 r ?_ ?_ p
    · intro j m
      have e : j ≠ i := fun y => q (y ▸ m)
      simp [vary,t _ m,e]
    intro j m
    by_cases e : j = i
    · subst j; simpa [vary,z] using l
    simpa [vary,e] using b j m

end
end Erdos1189.Orbit
