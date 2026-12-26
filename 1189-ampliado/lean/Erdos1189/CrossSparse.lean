import Erdos1189.AdaptiveAnswer
namespace Erdos1189.Cross
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}

/-! Coordinate operations for both sides of the interpolation problem.
Combine equal keys after each subtraction. -/

def dot (f : Index → R) (B : Raw R) := (B.map (fun p => p.2 * f p.1)).sum

def confined (p : Index → Prop) (B : Raw R) := ∀ b ∈ B.map Prod.fst, p b

theorem on_key {p : Index → Prop} (d : confined p B) (h : weight B b ≠ 0) : p b :=
  d b (Classical.byContradiction fun t => h (absent_amount t))

theorem dot_one (f : Index → R) (e : Index) : dot f [(e,1)] = f e := by simp [dot]

theorem dot_nil (f : Index → R) : dot f [] = 0 := by simp [dot]

theorem price_dot (f : Index → R) (B : Raw R) :
    price f (readOver (RingHom.id R) Unit B) = dot f B := by
  induction B with
  | nil => simp [readOver,dot_nil]
  | cons a B ih =>
    rcases a with ⟨b,t⟩
    rw [readOver,map_add,map_smul,price_cell,ih]
    simp [dot]

theorem dot_same {p : Index → Prop} {f g : Index → R}
    (d : confined p B) (h : ∀ i, p i → f i = g i) : dot f B = dot g B := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro t m
  rw [h _ (d _ (List.mem_map_of_mem m))]

theorem weight_dot (B : Raw R) (b : Index) :
    dot (fun i => if b = i then 1 else 0) B = weight B b := by
  induction B with
  | nil => rfl
  | cons t B ih =>
    rcases t with ⟨i,z⟩
    simp [dot,Adaptive.weight] at ih
    simp [dot,Adaptive.weight,amount,ih]

variable [DecidableEq R]

theorem dot_deduct (f : Index → R) (A B : Raw R) (z : R) :
    dot f (deduct A z B) = dot f A - z * dot f B := by
  simp only [←price_dot,read_deduct,map_sub,map_smul,RingHom.id_apply,smul_eq_mul]

theorem weight_deduct (A B : Raw R) (z : R) (b : Index) :
    weight (deduct A z B) b = weight A b - z * weight B b := by
  simp only [←weight_dot,dot_deduct]

theorem inherits {p : Index → Prop} (a : confined p A₀) (c : confined p B) (z : R) :
    confined p (deduct A₀ z B) := by
  intro b g
  simp only [deduct,pack,List.mem_map] at g
  obtain ⟨_,⟨i,h,rfl⟩,rfl⟩ := g
  have t := List.mem_dedup.mp (List.mem_filter.mp h).1
  simp only [List.map_append,List.map_map,Function.comp_def,List.mem_append] at t
  exact t.elim (a i) (c i)

omit [Field R] [DecidableEq R] in
theorem basic {p : Index → Prop} (t : p b) : confined p [(b,z)] := by
  simpa [confined]

end Erdos1189.Cross
