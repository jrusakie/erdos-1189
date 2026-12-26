import Erdos1189.PivotPick
namespace Erdos1189.Pivot
open Finset Matrix Erdos1189.Register Erdos1189.Hankel
noncomputable section
open scoped Classical
variable {K α ι : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Return the assignment itself, without a choice function on the
accepted language. Off the site list a fixed default is used. -/

variable [Inhabited α]

def expand (d : ℕ → Finset α) : (u : List ℕ) → Letters d u → ℕ → α
  | [],_ => fun _ => default
  | i::u,b =>
    let z : ↥(d i) × Letters d u := b
    Function.update (expand d u z.2) i z.1.val

def assignment (M : Machine K α) (d : ℕ → Finset α) (u : List ℕ) (c : Price d) :=
  (pick M d u c).map (expand d u)

theorem expands (n : u.Nodup) (e : accepts d u a) :
    ∀ i ∈ u, expand d u (word d a u e) i = a i := by
  induction u with
  | nil => simp
  | cons j u ih =>
    obtain ⟨q,n⟩ := List.nodup_cons.mp n
    intro i m
    rw [word,expand]
    rcases List.mem_cons.mp m with rfl|s
    · simp [join]
    have w : i ≠ j := fun y => q (y ▸ s)
    rw [Function.update_of_ne w]
    exact ih n _ _ s

variable {c : Price d}

theorem empty (n : u.Nodup) (p : ordered c) :
    assignment M d u c = none ↔ zeroTest M d u := by
  rw [assignment,Option.map_eq_none_iff,none_iff p]
  constructor
  · intro h a t
    rw [←word_value M t]
    exact h _
  intro q b
  obtain ⟨a,t,rfl⟩ := obtained n b
  rw [word_value,q _ t]

theorem minimizes (n : u.Nodup) (p : ordered c) (h : assignment M d u c = some a) :
    ∃ t : accepts d u a, score M u a ≠ 0 ∧
      ∀ z (b : accepts d u z), score M u z ≠ 0 → c u (word d a u t) ≤ c u (word d z u b) := by
  obtain ⟨w,e,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨t,q,rfl⟩ := obtained n w
  have v := expands n q
  have j : accepts d u (expand d u (word d t u q)) := fun i m => by rw [v i m]; exact q i m
  obtain ⟨a,b⟩ := least p e
  refine ⟨j,?_,fun z m y => ?_⟩
  · rwa [score_ext M v,←word_value M q]
  rw [agree j q v]
  exact b _ (by rwa [word_value])

end
end Erdos1189.Pivot
