import Erdos1189.FibreEigen
/-! Multiplication on a simultaneous eigenspace agrees with evaluation. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}


theorem add_made (f : Made a k u x) (g : Made a k u y) : Made a k u (x+y) := by
  simpa only [neg_one_smul,sub_neg_eq_add] using f.sub (g.scale (-1))

theorem compose_made (p : Made a k u (x-y)) (q : Made a k u (y-w)) :
    Made a k u (x-w) := by simpa only [sub_add_sub_cancel] using add_made p q

theorem scalar_step (q : Fits a k U S t) (i : ℕ) :
    weight S t (step i 1) = t i := by
  by_cases n : i ∈ S
  · exact weight_step n t
  rw [weight,step_support Nat.one_pos,ite_eq_right (by simpa using n),q.off i n]

def Carries (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) (x : Chain K Z)
    (S : Finset ℕ) (t : ℕ → K) (b : Index) :=
  Made a k u (bump k b x - weight S t b • x)

theorem carries_add (p : Carries a k u x S t b) (h : Carries a k u x S t c)
    (g : c.support ⊆ u.toFinset) : Carries a k u x S t (b+c) := by
  rw [Carries] at p h ⊢
  have v := p.lift g
  rw [map_sub,map_smul,bump_add] at v
  have f := h.scale (weight S t b)
  rw [smul_sub,smul_smul,←weight_add] at f
  exact compose_made v f

theorem carries_all (p : Eigen a k u x t) (q : Fits a k u.toFinset S t)
    (h : Legal u.toFinset k x) (m : b.support ⊆ u.toFinset) :
    Carries a k u x S t b := by
  have base : Carries a k u x S t 0 := by
    have e : weight S t 0 = 1 := by simp [weight]
    rw [Carries,h.plain,e,one_smul,sub_self]
    exact Made.nil ..
  induction b using Finsupp.induction_linear with
  | zero => exact base
  | add b c l r =>
    rw [plus_support,union_subset_iff] at m
    exact carries_add (l m.1) (r m.2) m.2
  | single i n =>
    induction n with
    | zero => rwa [Finsupp.single_zero]
    | succ n ih =>
      rw [Finsupp.single_add,plus_support,union_subset_iff] at m
      have mi : i ∈ u := List.mem_toFinset.mp (m.2 (by simp))
      rw [Finsupp.single_add]
      refine carries_add (ih m.1) ?_ m.2
      change Carries a k u x S t (step i 1)
      rw [Carries,scalar_step q]
      exact p i mi

def times (k : ℕ) (x : Chain K Z) : Chain K Z →ₗ[K] Chain K Z :=
  Erdos1189.Span.extend fun b _ => bump k b x

theorem times_cell : times k x (cell b l) = bump k b x := extend_cell _

theorem carries (p : Eigen a k u x t) (q : Fits a k u.toFinset S t)
    (h : Legal u.toFinset k x) (m : Legal u.toFinset k y) :
    Made a k u (times k x y - Span.test S t y • x) := by
  apply under m
  · rw [map_zero,map_zero,zero_smul,sub_zero]
    exact Made.nil ..
  · intro y w v f
    rw [map_add,map_add,add_smul,add_sub_add_comm]
    exact add_made v f
  intro j b l v
  rw [map_smul,map_smul,test_cell,times_cell,smul_eq_mul,←smul_smul,←smul_sub]
  exact (carries_all p q h v.1).scale _


theorem left_zero (x : Chain K Z) : times k 0 x = 0 := by
  induction x using build with
  | h0 => rw [map_zero]
  | add s t v w => rw [map_add,v,w,add_zero]
  | mul t b l => rw [map_smul,times_cell,map_zero,smul_zero]

theorem left_add (x y w : Chain K Z) : times k (x+y) w = times k x w + times k y w := by
  induction w using build with
  | h0 => simp
  | add s t v w => rw [map_add,v,w,map_add,map_add,add_add_add_comm]
  | mul t b l => simp only [map_smul,times_cell,map_add,smul_add]

theorem left_smul (t : K) (x y : Chain K Z) : times k (t • x) y = t • times k x y := by
  induction y using build with
  | h0 => simp
  | add s w v f => rw [map_add,v,f,map_add,smul_add]
  | mul a b l => simp only [map_smul,times_cell]; rw [smul_comm]

theorem times_ground (x y : Chain K Z) :
    times k (ground x) (ground y) = times k (ground y) (ground x) := by
  induction x using build with
  | h0 => rw [map_zero,map_zero,left_zero]
  | add p v h g => rw [map_add,left_add,h,g,map_add]
  | mul a b l =>
    rw [map_smul,left_smul,map_smul]
    congr 1
    induction y using build with
    | h0 => rw [map_zero,map_zero,left_zero]
    | add p v h g => rw [map_add,left_add,map_add,h,g]
    | mul s c d =>
      rw [map_smul,map_smul,left_smul]
      congr 1
      cases l <;> cases d <;> simp only [ground_cell,↓reduceIte,List.cons_ne_nil,
        times_cell,bump_cell,map_zero,add_comm b c]

end
end Erdos1189.Fibre
