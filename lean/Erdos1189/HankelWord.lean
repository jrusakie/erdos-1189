import Erdos1189.HankelOptimal
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Compare bounded words with the assignments indexed by all
naturals in the register interface. -/

def word (d : ℕ → Finset α) (a : ℕ → α) :
    (u : List ℕ) → accepts d u a → Letters d u
  | [],_ => nil d
  | i::u,h => join ⟨a i,h _ List.mem_cons_self⟩
      (word d a u (fun _ m => h _ (List.mem_cons_of_mem _ m)))

theorem spelled (M : Machine K α) (h : accepts d u a) :
    right M d u (word d a u h) = read M a u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    let e : accepts d u a := fun _ m => h _ (List.mem_cons_of_mem _ m)
    change M.turn i (a i) *ᵥ right M d u (word d a u e) = _
    rw [ih,Register.read]

theorem same (h : together M N d u) (y : accepts d u a) :
    score M u a = score N u a := by
  rw [score,score,←spelled M y,←spelled N y]
  exact h (word d a u y)

theorem agree (h : accepts d u a) {z : ℕ → α} (g : accepts d u z)
    (e : ∀ i ∈ u, a i = z i) : word d a u h = word d z u g := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [word,word]
    exact congrArg₂ (join (d:=d)) (Subtype.ext (e _ List.mem_cons_self))
      (ih _ _ (fun j m => e j (List.mem_cons_of_mem _ m)))

theorem obtained [Nonempty α] (n : u.Nodup) (b : Letters d u) :
    ∃ (a : ℕ → α) (h : accepts d u a), word d a u h = b := by
  induction u with
  | nil => exact ⟨fun _ => Classical.arbitrary _,fun _ m => (List.not_mem_nil m).elim,rfl⟩
  | cons i u ih =>
    obtain ⟨f,l⟩ := List.nodup_cons.mp n
    let c : ↥(d i) × Letters d u := b
    obtain ⟨a,h,e⟩ := ih l c.2
    let z := Function.update a i c.1.val
    have y (j : ℕ) (m : j ∈ u) : z j = a j :=
      Function.update_of_ne (show j ≠ i from fun t => f (t ▸ m)) _ _
    have g : accepts d (i::u) z := by
      intro j m
      rcases List.mem_cons.mp m with rfl|s
      · simp [z]
      rw [y j s]
      exact h j s
    refine ⟨z,g,?_⟩
    rw [word]
    exact congrArg₂ (join (d:=d)) (Subtype.ext (Function.update_self ..))
      ((agree _ h y).trans e)

end
end Erdos1189.Hankel
