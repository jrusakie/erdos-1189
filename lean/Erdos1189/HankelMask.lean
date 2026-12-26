import Erdos1189.HankelBound
import Erdos1189.RegisterRemainder
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}
    {c : ℕ → α → ℕ} {x : ℕ}

/-! Masking by degree has a local implementation. Only a
single designated letter per site is free. -/

variable {z : ℕ → α}

def weight (z : ℕ → α) (i : ℕ) (t : α) := if t = z i then 0 else 1

def cost (z a : ℕ → α) (u : List ℕ) :=
  (u.toFinset.filter fun i => a i ≠ z i).card

def mask (M : Machine K α) (u : List ℕ) (z : ℕ → α) (k : ℕ) :=
  times M (Register.count (fun i a => a ≠ z i) u.length (fun j => if j ≤ k then 1 else 0))

theorem read_mask (M : Machine K α) (n : u.Nodup) (z a : ℕ → α) (k : ℕ) :
    score (mask M u z k) u a = if cost z a u ≤ k then score M u a else 0 := by
  rw [mask,times_score,count_score _ _ n]
  unfold cost
  simp [mul_ite]

theorem cost_word (n : u.Nodup) (z : ℕ → α) (h : accepts d u a) :
    load d (weight z) u (word d a u h) = cost z a u := by
  induction u with
  | nil => simp [load,cost]
  | cons i u ih =>
    obtain ⟨f,l⟩ := List.nodup_cons.mp n
    let e : accepts d u a := fun _ m => h _ (List.mem_cons_of_mem _ m)
    change weight z i (a i) + load d (weight z) u (word d a u e) = _
    rw [ih l]
    have y : i ∉ u.toFinset.filter fun j => a j ≠ z j := by simp [f]
    simp only [cost,List.toFinset_cons,filter_insert,weight]
    by_cases q : a i = z i <;> simp [q,y,Nat.add_comm]

theorem cut [Nonempty α] (M : Machine K α) (n : u.Nodup) (z : ℕ → α)
    (k : ℕ) (d : ℕ → Finset α) : sparse (mask M u z k) d (weight z) k u := by
  intro b t
  obtain ⟨a,h,rfl⟩ := obtained n b
  rw [cost_word n]
  by_contra q
  apply t
  change _ ⬝ᵥ right _ d u (word d a u h) = 0
  rw [spelled]
  exact (read_mask _ n _ _ _).trans (ite_eq_right q)

theorem filtered [Nonempty α] (M : Machine K α) (n : u.Nodup) (k : ℕ)
    (t : ∀ i ∈ u, z i ∈ d i) (f : ∀ i ∈ u, (d i).card ≤ x) (y : 1 ≤ x) :
    ∃ N, width N ≤ bound u k x ∧ verify (mask M u z k) N d u := by
  refine affordable n (cut M n z k d) ?_ y
  intro i h
  refine ⟨f i h,⟨z i,t i h⟩,fun s g => ?_⟩
  have b : s.val ≠ z i := fun e => g (Subtype.ext e)
  simp [weight,b]

end
end Erdos1189.Hankel
