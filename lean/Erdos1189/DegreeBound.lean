import Erdos1189.Survivor
/-! Multiplication by a challenge raises each individual degree by at most one. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}

def Below (i m : ℕ) (x : Chain K Z) := within (fun b => b i ≤ m) x

theorem Below.mono (f : Below i m x) (t : m ≤ n) : Below i n x :=
  within.weak f (fun _ q => q.trans t)

theorem Below.add (p : Below i m x) (q : Below i m y) :
    Below i m (x+y) := within.plus p q

theorem Below.sub (p : Below i m x) (q : Below i m y) :
    Below i m (x-y) := within.minus p q

theorem Below.scale (p : Below i m x) (t : K) :
    Below i m (t • x) := within.smul p _

theorem Below.atom (h : b i ≤ m) (l : List Z) : Below i m (cell (K:=K) b l) :=
  within.atom h l

theorem Below.zero (i m : ℕ) : Below i m (0 : Chain K Z) := within.zero _

theorem Below.tagged (h : Below i m x) (z : Z) : Below i m (tag z x) := by
  apply under h
  · rw [map_zero]; exact .zero _ _
  · intros x y s t; rw [map_add]; exact .add s t
  · intro a b l q
    rw [map_smul,tag_cell]
    exact (Below.atom q (z::l)).scale _

theorem Below.shift (p : Below i m x) (k : ℕ) (c : Index) :
    Below i (m+c i) (bump k c x) := by
  apply under p
  · rw [map_zero]; exact .zero _ _
  · intros x y s t; rw [map_add]; exact .add s t
  · intro a b l q
    rw [map_smul,bump_cell]
    split
    · exact (Below.atom (by rw [Finsupp.add_apply]; exact Nat.add_le_add_right q _) l).scale _
    · rw [smul_zero]; exact .zero _ _

theorem Below.act (p : Below i m x) (k j : ℕ) (t : K) :
    Below i (m+if j = i then 1 else 0) (factor k j t x) := by
  rw [factor_apply]
  have h := p.shift k (step j 1)
  rw [step,Finsupp.single_apply] at h
  exact h.sub ((p.mono (Nat.le_add_right ..)).scale t)

theorem Below.row (p : Below i m x) (f : u.Nodup) (a : Z → ℕ → K) (z : Z) (k : ℕ) :
    Below i (m+if i ∈ u then 1 else 0) (product a k z u x) := by
  induction u with
  | nil => simpa only [product_nil,List.not_mem_nil,↓reduceIte,add_zero] using p
  | cons j u ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp f
    have q := (ih d).act k j (a z j)
    by_cases h : j = i
    · subst j
      simpa [n,product_cons] using q
    · simpa [h,Ne.symm h,product_cons] using q

theorem Below.boundary (p : Below i m x) (f : u.Nodup) (a : Z → ℕ → K) (k : ℕ) :
    Below i (m+1) (delta a k u x) := by
  apply under p
  · rw [map_zero]; exact .zero _ _
  · intros x y s t; rw [map_add]; exact .add s t
  · intro t b l q
    rw [map_smul]
    apply Below.scale
    induction l with
    | nil => rw [delta_empty]; exact .zero _ _
    | cons z l ih =>
      rw [delta_cons]
      apply Below.sub _ (ih.tagged z)
      exact ((Below.atom q l).row f a z k).mono (by split <;> omega)

theorem max_deg (x : Chain K Z) (i : ℕ) : ∃ n, Below i n x :=
  ⟨x.support.sup (fun t => t.1 i),fun _ h => le_sup (f:=fun t => t.1 i) h⟩

theorem vanishes (p : Legal U 0 x) (i m : ℕ) : Below i m x := by
  intro t h
  have v := Nat.eq_zero_of_le_zero (p t h).2
  rw [card_eq_zero,Finsupp.support_eq_empty] at v
  simp [v]

end
end Erdos1189.Span
