import Erdos1189.Accumulate

/-! Generators persist in lower degrees when the budget increases.
Heights become irrelevant in every degree up to j at the sharp bound for j. -/
namespace Erdos1189.Transport
open Finset Grid
variable {F H : Collection} {j k x y : ℕ}

def through (F : Collection) (j : ℕ) := F.filter fun G => G.card ≤ j

theorem Represents.through (r : Represents k x F) (cap : j ≤ k) :
    Represents j x (Transport.through F j) := by
  constructor
  · intro G m
    obtain ⟨g,b⟩ := mem_filter.mp m
    exact ⟨(r.1 _ g).1,b,(r.1 _ g).2.2⟩
  · rintro A ⟨a,c,u⟩
    obtain ⟨G,g,h⟩ := r.2 A ⟨a,c.trans cap,u⟩
    exact ⟨_,mem_filter.mpr ⟨g,h.card.trans c⟩,h⟩

theorem through_basis (F : Collection) (j : ℕ) :
    through (basis F) j = basis (through F j) := by
  ext G
  constructor
  · intro h
    obtain ⟨p,c⟩ := mem_filter.mp h
    obtain ⟨g,n⟩ := mem_basis.mp p
    exact mem_basis.mpr ⟨mem_filter.mpr ⟨g,c⟩,fun A a => n A (mem_filter.mp a).1⟩
  · intro h
    obtain ⟨p,n⟩ := mem_basis.mp h
    obtain ⟨g,c⟩ := mem_filter.mp p
    exact mem_filter.mpr ⟨mem_basis.mpr ⟨g,fun A a l =>
      n A (mem_filter.mpr ⟨a,l.card.trans c⟩) l⟩,c⟩

theorem bounded_core {A : Mask} (h : IsIrreducibleCoveringSet A) (c : A.card ≤ j)
    (b : 3*2^(j-3) ≤ x) : ∀ d ∈ A, d ≤ x := by
  intro d m
  have v := Nat.le_of_dvd (Nat.pos_of_ne_zero (period_ne h.1.1)) (divides_period m)
  exact v.trans ((sharp_cutoff h ((by decide : 3 ≤ 5).trans (at_least_five h))).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.sub_le_sub_right c 3))).trans b))

theorem Represents.stable (r : Represents j x F)
    (a : 3*2^(j-3) ≤ x) (b : 3*2^(j-3) ≤ y) :
    Represents j y (basis F) := by
  constructor
  · intro G m
    obtain ⟨h,c,_⟩ := r.trim.1 G m
    exact ⟨h,c,bounded_core (r.critical m) c b⟩
  · rintro A ⟨w,c,_⟩
    obtain ⟨B,s,h⟩ := reduce_to_irreducible w
    have d := (card_le_card s).trans c
    obtain ⟨G,g,l⟩ := r.trim.2 B ⟨h.1,d,bounded_core h d a⟩
    exact ⟨_,g,l.trans (sub_leads s)⟩

theorem through_gen (h : j ≤ k) (x : ℕ) :
    through (generators k x).1 j = (generators j x).1 := by
  obtain ⟨F,r⟩ := finite_rep k x
  rw [generators_ok r,generators_ok (r.through h)]
  exact through_basis F j

theorem gen_stable (a : 3*2^(j-3) ≤ x) (b : 3*2^(j-3) ≤ y) :
    (generators j x).1 = (generators j y).1 := by
  obtain ⟨F,r⟩ := finite_rep j x
  rw [generators_ok r,generators_ok (r.stable a b)]
  exact (r.canonical r.trim)

end Erdos1189.Transport
