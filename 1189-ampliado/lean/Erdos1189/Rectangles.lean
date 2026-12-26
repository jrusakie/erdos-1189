import Erdos1189.CubeAll
/-! Change basis from adjacent vertices to the endpoints of longer intervals. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

def flip (n : ℕ) : ℚ := -(-1:ℚ)^n

theorem flip_one : flip 1 = 1 := by simp [flip]

theorem flip_next (m : ℕ) : flip (m+1) = -flip m := by simp [flip,pow_succ]

theorem flip_twice (m : ℕ) : flip m * flip m = 1 := by
  rw [flip,neg_mul_neg,←mul_pow]
  simp

theorem endpoints (F : ℕ → ℚ) (r : ℕ) :
    (∀ n ≤ r, F n + F (n+1) = 0) ↔
      (∀ m, 0 < m → m ≤ r+1 → F 0 + flip m * F m = 0) := by
  constructor
  · intro h m p t
    induction m with
    | zero => omega
    | succ m ih =>
      have q := h m (by omega)
      by_cases e : m = 0
      · subst m; simpa [flip_one] using q
      rw [flip_next,eq_neg_of_add_eq_zero_right q,neg_mul_neg]
      exact ih (by omega) (by omega)
  · intro h n t
    have q := h (n+1) (by omega) (by omega)
    by_cases e : n = 0
    · subst n; simpa [flip_one] using q
    rw [flip_next,neg_mul] at q
    have y := h n (by omega) (by omega)
    have z : flip n * (F n + F (n+1)) = 0 := by
      rw [mul_add]; linarith
    have g : flip n ≠ 0 := by simp [flip]
    exact (mul_eq_zero.mp z).resolve_left g

def close (f : Index → ℚ) : List ℕ → Index → ℚ
  | [],b => f b
  | i::u,b => close f u b + close f u (b+step i 1)

def far (f : Index → ℚ) (a : ℕ → ℕ) : List ℕ → Index → ℚ
  | [],b => f b
  | i::u,b => far f a u b + flip (a i) * far f a u (b+step i (a i))

theorem far_congr (e : ∀ i ∈ u, a i = g i) (f : Index → ℚ) (b : Index) :
    far f a u b = far f g u b := by
  induction u generalizing b with
  | nil => rfl
  | cons i u ih =>
    have w := ih (fun j m => e j (List.mem_cons_of_mem _ m))
    rw [far,far,e i List.mem_cons_self,w,w]

theorem close_add (f p : Index → ℚ) (t : ℚ) :
    close (fun e => f e + t * p e) u b = close f u b + t * close p u b := by
  induction u generalizing b with
  | nil => rfl
  | cons i u ih => rw [close,close,close,ih,ih]; ring

theorem close_move (f : Index → ℚ) (c : Index) :
    close (fun e => f (e+c)) u b = close f u (b+c) := by
  induction u generalizing b with
  | nil => rfl
  | cons i u ih => rw [close,close,ih,ih,add_right_comm b]

theorem far_add (f p : Index → ℚ) (t : ℚ) :
    far (fun e => f e + t * p e) a u b = far f a u b + t * far p a u b := by
  induction u generalizing b with
  | nil => rfl
  | cons i u ih => rw [far,far,far,ih,ih]; ring

theorem far_move (f : Index → ℚ) (c : Index) :
    far (fun e => f (e+c)) a u b = far f a u (b+c) := by
  induction u generalizing b with
  | nil => rfl
  | cons i u ih => rw [far,far,ih,ih,add_right_comm b]
end
end Erdos1189.Pattern
