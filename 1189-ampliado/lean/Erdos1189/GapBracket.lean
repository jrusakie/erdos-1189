import Erdos1189.GapSpectrum
namespace Erdos1189.RankGap
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open scoped Classical
variable {F G : List Col} {E : List Mask} {f : Mask → Col} {Q : Mask → Prop}

/-! The minimum is the first positive difference. Bracket by
doubling, then halve, never evaluating at the exponential bound
unless it is actually needed. -/

variable {a₁ a₂ : ℕ}

def bisect (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,b => b
  | n+1,a,b =>
    let z := (a+b)/2
    if mass k z = 0 then bisect k n z b else bisect k n a z

def ceiling (k : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | n+1,b => if mass k b = 0 then ceiling k n (2*b) else b

def solve (k : ℕ) :=
  if 5 ≤ k then
    let x := ceiling k k (k+1)
    some (bisect k (Nat.log 2 x + 1) 0 x)
  else none

theorem none_below : mass k x = 0 ↔ ∀ i ∈ largestModulus k, x < i := by
  simpa only [not_exists,not_and,not_le,Nat.not_lt,nonpos_iff_eq_zero] using
    (not_congr (possible (k:=k) (x:=x)))

theorem exact_at : IsLeast (largestModulus k) x ↔
    0 < mass k x ∧ mass k (x-1) = 0 := by
  rw [possible,none_below]
  constructor
  · intro j
    have := size_lower j.1
    exact ⟨⟨_,j.1,le_rfl⟩,fun i h => by have := j.2 h; omega⟩
  rintro ⟨⟨i,y,z⟩,g⟩
  have : i = x := by have := g i y; omega
  exact ⟨this ▸ y,fun j h => by have := g j h; omega⟩

theorem halving (v : mass k a₁ = 0) (p : 0 < mass k a₂)
    (w : a₂ ≤ a₁ + 2^n) : IsLeast (largestModulus k) (bisect k n a₁ a₂) := by
  induction n generalizing a₁ a₂ with
  | zero =>
    rw [bisect,exact_at]
    rw [pow_zero] at w
    have h := none_below.mp v
    exact ⟨p,none_below.mpr (fun i y => by have := h i y; omega)⟩
  | succ n ih =>
    rw [pow_succ] at w
    rw [bisect]
    split
    next t => exact ih t p (by omega)
    next t => exact ih v (Nat.pos_of_ne_zero t) (by omega)

theorem doubled (h : ∃ i ∈ largestModulus k, i ≤ 2^n*x) :
    0 < mass k (ceiling k n x) := by
  induction n generalizing x with
  | zero =>
    rw [ceiling,possible]
    simpa using h
  | succ n ih =>
    rw [ceiling]
    split
    · exact ih (by rwa [←mul_assoc,←pow_succ])
    next e => exact Nat.pos_of_ne_zero e

theorem ready (h : 5 ≤ k) : 0 < mass k (ceiling k k (k+1)) := by
  apply doubled
  refine ⟨_,(sharp_maximum k h).1,?_⟩
  rw [mul_comm (2^k)]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 3))

theorem exact (h : 5 ≤ k) : ∃ x, solve k = some x ∧ IsLeast (largestModulus k) x := by
  let x := ceiling k k (k+1)
  have f : x ≤ 0 + 2^(Nat.log 2 x + 1) := by
    rw [zero_add]
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  refine ⟨_,?_,halving (none_below.mpr (fun i v => (Nat.zero_lt_succ _).trans_le (size_lower v)))
    (ready h) f⟩
  rw [solve,ite_eq_left h]

theorem returns (h : 5 ≤ k) : solve k = some (erdos_1189.parts.ii.answer k).1 := by
  obtain ⟨x,g,i⟩ := exact h
  exact g.trans (congrArg some (i.unique
    (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1))

end Erdos1189.RankGap
