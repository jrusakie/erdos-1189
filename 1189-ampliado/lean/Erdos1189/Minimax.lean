import Erdos1189.Bottleneck

/-! A min-max formula for every feasible degree j in one box.
The input to the order-statistic calculation is divisibility alone. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D G : Mask} {k x n j t f : ℕ} {P F : Collection}

def scores (F : Collection) (x j : ℕ) :=
  (components F x j).image fun b => bottleneck b.1 b.2

theorem score_member (r : Represents k x F) (cap : j ≤ k) (s : t ∈ scores F x j) :
    t ∈ largestModulus j ∧ t ≤ x := by
  obtain ⟨⟨G,D⟩,m,rfl⟩ := mem_image.mp s
  obtain ⟨g,_,_,l⟩ := mem_components.mp m
  have v := first_terminal l (r.1 _ g).1.nonempty
  exact (spectrum_iff r cap).mp (mem_biUnion.mpr ⟨(G,D),m,v.1⟩)

theorem score_below (r : Represents k x F) (cap : j ≤ k) (m : n ∈ largestModulus j)
    (b : n ≤ x) : ∃ t ∈ scores F x j, t ≤ n := by
  obtain ⟨⟨G,D⟩,v,h⟩ := mem_biUnion.mp ((spectrum_iff r cap).mpr ⟨m,b⟩)
  obtain ⟨g,_,_,l⟩ := mem_components.mp v
  exact ⟨_,mem_image_of_mem _ v,(first_terminal l (r.1 _ g).1.nonempty).2 h⟩

theorem score_exact (r : Represents k x F) (cap : j ≤ k) :
    IsLeast (↑(scores F x j) : Set ℕ) t ↔ IsLeast (largestModulus j) t ∧ t ≤ x := by
  constructor
  · intro l
    obtain ⟨m,b⟩ := score_member r cap l.1
    refine ⟨⟨m,fun n a => ?_⟩,b⟩
    by_cases h : n ≤ x
    · obtain ⟨u,i,g⟩ := score_below r cap a h
      exact (l.2 i).trans g
    omega
  · rintro ⟨l,b⟩
    obtain ⟨u,i,g⟩ := score_below r cap l.1 b
    have e := g.antisymm (l.2 (score_member r cap i).1)
    exact ⟨e ▸ i,fun _ h => l.2 (score_member r cap h).1⟩

def orders (k x j : ℕ) :=
  let Z := scores (generators k x).1 x j
  if e : Z.Nonempty then some (Z.min' e) else none

theorem orders_iff (cap : j ≤ k) :
    orders k x j = some t ↔ IsLeast (largestModulus j) t ∧ t ≤ x := by
  rw [←score_exact (generator_rep k x) cap]
  unfold orders
  dsimp only
  split
  · rename_i e
    have l := isLeast_min' _ e
    rw [Option.some.injEq]
    exact ⟨fun h => h ▸ l,fun h => l.unique h⟩
  · rename_i e
    exact iff_of_false (by simp) (fun h => e ⟨_,h.1⟩)

def searchOrders (k : ℕ) : ℕ → ℕ → Option ℕ
  | 0,x => orders k x k
  | f+1,x =>
    match orders k x k with
    | some t => some t
    | none => searchOrders k f (2*x)

theorem order_exists (m : n ∈ largestModulus k) (b : n ≤ x) :
    ∃ t, orders k x k = some t := by
  obtain ⟨t,i,_⟩ := score_below (generator_rep k x) (le_refl k) m b
  have s : (scores (generators k x).1 x k).Nonempty := ⟨t,i⟩
  exact ⟨_,(orders_iff (le_refl k)).mpr ((score_exact (generator_rep k x)
    (le_refl k)).mp (isLeast_min' _ s))⟩

theorem searchOrders_ok (m : n ∈ largestModulus k) (b : n ≤ x*2^f) :
    ∃ t, searchOrders k f x = some t ∧ IsLeast (largestModulus k) t := by
  induction f generalizing x with
  | zero =>
    obtain ⟨t,h⟩ := order_exists m (x:=x) (by simpa using b)
    exact ⟨t,h,((orders_iff (le_refl k)).mp h).1⟩
  | succ f ih =>
    rw [searchOrders]
    cases h : orders k x k with
    | none =>
      apply ih
      rw [mul_comm 2 x,mul_assoc,←pow_succ']
      exact b
    | some t => exact ⟨t,rfl,((orders_iff (le_refl k)).mp h).1⟩

def hallValue (k : ℕ) := if 5 ≤ k then searchOrders k k (k+1) else none

theorem hallValue_exact (h : 5 ≤ k) :
    ∃ t, hallValue k = some t ∧ IsLeast (largestModulus k) t := by
  rw [hallValue,ite_eq_left h]
  exact searchOrders_ok (sharp_maximum k h).1
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

theorem hallValue_eq (k : ℕ) : hallValue k = hunt k := by
  by_cases h : 5 ≤ k
  · obtain ⟨t,e,l⟩ := hallValue_exact h
    exact e.trans (hunt_of_least l).symm
  · rw [hallValue,ite_eq_right h,(hunt_none.mpr (by omega))]

end Erdos1189.Transport
