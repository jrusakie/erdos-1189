import Erdos1189.ChainBoundary
/-! Stability of the row and exponent constraints. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}

def Valid (U : Finset ℕ) (k : ℕ) (b : Index) :=
  b.support ⊆ U ∧ b.support.card ≤ k

def Legal (U : Finset ℕ) (k : ℕ) (x : Chain K Z) := within (Valid U k) x

theorem Legal.term (h : Valid U k b) : Legal U k (cell (K:=K) b l) := within.atom h l

theorem Legal.zero (U : Finset ℕ) (k : ℕ) : Legal U k (0 : Chain K Z) := within.zero _

theorem Legal.add (p : Legal U k x) (q : Legal U k y) :
    Legal U k (x+y) := within.plus p q

theorem Legal.sub (p : Legal U k x) (q : Legal U k y) :
    Legal U k (x-y) := within.minus p q

theorem Legal.scale (p : Legal U k x) (t : K) :
    Legal U k (t • x) := within.smul p _

theorem Legal.tagged (p : Legal U k x) (z : Z) : Legal U k (tag z x) := by
  apply under p
  · rw [map_zero]; exact .zero _ _
  · intros x y s t; rw [map_add]; exact .add s t
  · intro a b l q
    rw [map_smul,tag_cell]
    exact (Legal.term q).scale _

theorem Legal.shift (p : Legal U k x) (h : c.support ⊆ U) :
    Legal U k (bump k c x) := by
  apply under p
  · rw [map_zero]; exact .zero _ _
  · intros x y s t; rw [map_add]; exact .add s t
  · intro a b l q
    rw [map_smul,bump_cell]
    split
    next t =>
      exact (Legal.term ⟨by rw [plus_support]; exact union_subset q.1 h,t⟩).scale _
    · rw [smul_zero]; exact .zero _ _

theorem Legal.act (p : Legal U k x) (h : i ∈ U) (t : K) :
    Legal U k (factor k i t x) :=
  (p.shift (by rw [step_support Nat.one_pos]; exact singleton_subset_iff.mpr h)).sub (p.scale _)

theorem Legal.plain (p : Legal U k x) : bump k 0 x = x := by
  apply under p
  · rw [map_zero]
  · intros x y s t; rw [map_add,s,t]
  · intro a b l q
    rw [map_smul,bump_cell,add_zero,ite_eq_left q.2]

theorem bump_zero (h : k < b.support.card) (x : Chain K Z) : bump k b x = 0 := by
  induction x using build with
  | h0 => simp
  | add x y f g => simp only [map_add,f,g,add_zero]
  | mul t c l =>
    have u : k < (c+b).support.card := by
      rw [plus_support]
      exact h.trans_le (card_le_card subset_union_right)
    rw [map_smul,bump_cell,ite_eq_right u.not_ge,smul_zero]

def Made (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) (x : Chain K Z) :=
  ∃ y, Legal u.toFinset k y ∧ delta a k u y = x

theorem Made.nil (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) : Made a k u 0 :=
  ⟨_,.zero _ _,map_zero _⟩

theorem Made.sub (p : Made a k u x) (q : Made a k u y) :
    Made a k u (x-y) := by
  obtain ⟨b,h,rfl⟩ := p
  obtain ⟨c,g,rfl⟩ := q
  exact ⟨_,h.sub g,map_sub ..⟩

theorem Made.scale (p : Made a k u x) (t : K) : Made a k u (t • x) := by
  obtain ⟨b,h,rfl⟩ := p
  exact ⟨_,h.scale t,map_smul ..⟩

theorem Made.cancel {t : K} (p : Made a k u (t • x)) (h : t ≠ 0) : Made a k u x := by
  simpa only [inv_smul_smul₀ h] using p.scale t⁻¹

theorem Made.move (p : Made a k u x) (h : d ∈ u) (t : K) :
    Made a k u (factor k d t x) := by
  obtain ⟨b,g,rfl⟩ := p
  exact ⟨_,g.act (List.mem_toFinset.mpr h) t,delta_factor ..⟩

theorem Made.lift (p : Made a k u x) (h : b.support ⊆ u.toFinset) :
    Made a k u (bump k b x) := by
  obtain ⟨y,g,rfl⟩ := p
  exact ⟨_,g.shift h,delta_bump ..⟩

end
end Erdos1189.Span
