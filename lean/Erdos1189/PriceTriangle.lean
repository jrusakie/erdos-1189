import Erdos1189.AllWeights
/-! An obstruction using three choices of positive integers. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

def same (S : Finset ℕ) (a g : ℕ → ℕ) := ∀ i ∈ S, a i = g i

theorem same_pattern (h : same S a g) : trace a S = trace g S := by
  ext i
  rw [weight_at,weight_at]
  by_cases q : i ∈ S
  · rw [ite_eq_left q,ite_eq_left q,h i q]
  rw [ite_eq_right q,ite_eq_right q]

theorem triangle {z : ℕ → ℕ}
    (p : ∀ i ∈ U, 0 < a i) (q : ∀ i ∈ U, 0 < g i) (r : ∀ i ∈ U, 0 < z i)
    (e : groups L k U z = groups L k U a ∪ groups L k U g)
    (d : Disjoint (groups L k U a) (groups L k U g))
    (h : ∀ T ∈ groups L k U a, same T a z) (t : ∀ T ∈ groups L k U g, same T g z) :
    ¬ Priced L k U := by
  rintro ⟨f,w⟩
  have x := w z r
  have y := w a p
  have v := w g q
  rw [score,e,sum_union d] at x
  have s (a : ℕ → ℕ) (u : ∀ T ∈ groups L k U a, same T a z) :
      ∑ T ∈ groups L k U a, f (trace z T) = score L k U f a :=
    sum_congr rfl fun T m => congrArg f (same_pattern (u T m)).symm
  rw [s a h,s g t,y,v] at x
  norm_num at x

def Nine : Finset ℕ := {3,4,6,8,9,12,18,24,36}

theorem nine_period : period Nine = 72 := by decide

theorem nine_valid : ∀ i ∈ Nine, 1 < i := by decide

def assign (m n d : ℕ) := if d = 3 then m else if d = 4 then n else
    if d = 18 ∨ d = 24 then 2 else if d = 36 then 3 else 1

theorem assign_pos (h : 0 < m) (t : 0 < n) (i : ℕ) : 0 < assign m n i := by
  unfold assign
  split_ifs <;> omega

def bit (T : Finset ℕ) (d : ℕ) : ℕ := if d ∈ T then 1 else 0

theorem bit_le (T : Finset ℕ) (d : ℕ) : bit T d ≤ 1 := by
  unfold bit
  split <;> omega

theorem bit_zero (T : Finset ℕ) (d : ℕ) : bit T d = 0 ↔ d ∉ T := by simp [bit]

def common (T : Finset ℕ) := 2*bit T 6 + bit T 12 + bit T 24 + bit T 36

theorem common_le (T : Finset ℕ) : common T ≤ 5 :=
  calc
    _ ≤ 2*1+1+1+1 := by
      unfold common
      gcongr <;> apply bit_le
    _ = _ := rfl

theorem full_sum (s : T ⊆ Nine) (m n : ℕ) :
    ∑ i ∈ T, assign m n i * (72/i) =
        24*m*bit T 3 + 18*n*bit T 4 + 6*common T + 9*bit T 8 + 8*(bit T 9 + bit T 18) := by
  calc
    _ = ∑ i ∈ Nine, bit T i * (assign m n i * (72/i)) := by
      rw [← sum_subset s (show ∀ i ∈ Nine, i ∉ T →
          bit T i * (assign m n i * (72/i)) = 0 from fun i _ h => by simp [bit,h])]
      exact sum_congr rfl fun i h => by simp [bit,h]
    _ = _ := by
      norm_num [Nine,sum_insert,assign,common]
      ring

theorem digits_pos (s : T ⊆ Nine) (v : T ≠ ∅) :
    0 < bit T 3 + bit T 4 + common T + bit T 8 + (bit T 9 + bit T 18) := by
  by_contra! h
  rw [common] at h
  have y (i : ℕ) (g : i ∈ T) : bit T i = 1 := by simp [bit,g]
  obtain ⟨i,m⟩ := nonempty_iff_ne_empty.mpr v
  have z := s m
  have f := y i m
  simp only [Nine,mem_insert,mem_singleton] at z
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
end
end Erdos1189.Pattern
