import Erdos1189.EarlyPrimes
/-! The prefix of a greedy order has no skipped exponent.
Comparing two first digits also enforces increasing prime order. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Erdos1189BBMST
open Count1189 (Path Many fresh_count finiteCounts)
variable {p t s k n j i : ℕ} {a b d : ℝ}
variable {P : ℕ} {x y : ℝ} {M : Finset ℕ}
def Tracks (P : ℕ) (f : Stream) (n : ℕ) :=
  ∀ p t, (p,t) ∈ portfolio f n ↔ t < P.factorization p

theorem unused (l : i < (ranking k).length) : greedy k i ∉ portfolio (greedy k) i := by
  intro m
  obtain ⟨j,s,e⟩ := mem_image.mp m
  have b := mem_range.mp s
  exact b.ne (greedy_injective le_rfl (mem_range.mpr (b.trans l)) (mem_range.mpr l) e)

theorem novel (h : 0 < k) (l : i ≤ span k) (g : Tracks P (greedy k) i) :
    P.factorization (greedy k i).1 = (greedy k i).2 := by
  obtain ⟨p,t,u⟩ : ∃ p t, greedy k i = (p,t) := ⟨_,_,rfl⟩
  have v := l.trans_lt (span_lt h)
  have m := greedy_mem v
  have n := unused v
  rw [u] at m n ⊢
  obtain ⟨q,a,y⟩ := mem_tags.mp m
  change p.Prime at q
  apply le_antisymm (le_of_not_gt fun b => n ((g p t).mpr b))
  by_contra! e
  have b : (p,P.factorization p) ∈ tags k :=
    mem_tags.mpr ⟨q,a,e.trans y⟩
  have r : speed (greedy k i) < speed (p,P.factorization p) := by
    rw [u]
    exact div_lt_div_of_pos_right (tau_strict e) (weight_pos (i:=(p,t)) q)
  obtain ⟨j,w,f⟩ := rapid b r
  exact (lt_irrefl (P.factorization p)) ((g _ _).mp (mem_image.mpr ⟨j,mem_range.mpr w,f⟩))

theorem tracked_before (h : 0 < k) (l : i ≤ span k) (g : Tracks P (greedy k) i) :
    earlier (greedy k i).1 ⊆ P.primeFactors := by
  intro q m
  obtain ⟨a,p⟩ := mem_filter.mp m
  have b := mem_range.mp a
  obtain ⟨r,o,_⟩ := mem_tags.mp (greedy_mem (l.trans_lt (span_lt h)))
  have ze := p.two_le
  have t : fee (q,0) < fee (greedy k i) := by simp only [fee]; omega
  have e : (q,0) ∈ tags k := mem_tags.mpr ⟨p,t.le.trans o,h⟩
  have s : speed (greedy k i) < speed (q,0) := by
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Count1189.anti 0 (greedy k i).2 (by omega)) (weight_nonneg (greedy k i)))
    exact div_lt_div_of_pos_left (tauTerm_pos 0) (weight_pos (i:=(q,0)) p)
      (Nat.cast_lt.mpr t)
  obtain ⟨j,x,y⟩ := rapid e s
  have f : 0 < P.factorization q := (g q 0).mp (mem_image.mpr ⟨j,mem_range.mpr x,y⟩)
  rw [←Nat.support_factorization,Finsupp.mem_support_iff]
  exact f.ne'

theorem track_step {f : Stream} (v : P ≠ 0) (g : Tracks P f i)
    (a : (f i).1.Prime) (e : P.factorization (f i).1 = (f i).2) :
    Tracks (P*(f i).1) f (i+1) := by
  intro p t
  rw [portfolio,range_add_one,image_insert,mem_insert,Nat.factorization_mul v a.ne_zero,
    Finsupp.add_apply,a.factorization,Finsupp.single_apply]
  change ((p,t) = f i ∨ (p,t) ∈ portfolio f i) ↔ _
  rw [g,Prod.ext_iff]
  by_cases q : (f i).1 = p
  · subst p
    simp only [e,ite_true, true_and]
    omega
  · simp [q,Ne.symm q]

end
end Erdos1189.Refined
