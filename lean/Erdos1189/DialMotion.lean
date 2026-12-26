import Erdos1189.DialValues
namespace Erdos1189.Barrier.Dial
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
open Erdos1189.Box Erdos1189.Low
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {ξ : K} {P : Collection}

/-! As long as the alphabet ends before p−1 the nonzero coordinates
can move by every required amount without falling out. -/

variable [Fact p.Prime] (b : 7 ≤ p)

include b in
theorem moving (g : r < p-2) : walks (period (hand p)) (value p) r := by
  apply full_walks _ (surjects b)
  intro i h n _ v e
  let c : ZMod p := ((period (hand p) / i.val : ℕ) : ZMod p)
  have f : c ≠ 0 := fun u => h (by change -c = 0; rw [u,neg_zero])
  have s : ((n+1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun d => (show n+1 < p by omega).not_ge (Nat.le_of_dvd (by omega) d)
  apply (mul_ne_zero s f)
  change -c = (n : ZMod p) * c at e
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,←e,neg_add_cancel]

include b in
theorem incomplete : punctured (period (hand p)) (value p) (center (p-1)) := by
  constructor
  · obtain ⟨i,h⟩ := surjects b 1 one_ne_zero
    exact ⟨i,h.symm ▸ one_ne_zero⟩
  intro z
  by_cases a : ∃ i ∈ base (p-1), z ≡ center (p-1) i [MOD i]
  · obtain ⟨i,m,e⟩ := a
    exact Or.inr ⟨⟨_,low m⟩,fixed b m,e⟩
  push Not at a
  rw [full Fact.out b]
  exact Or.inl (mul_dvd_mul (low_nat z a) dvd_rfl)

omit [Fact p.Prime] in
theorem threshold (q : p.Prime) (a : 7 ≤ p) (s : 2*p*p ≤ k) (v : 2*p*p ≤ x)
    {w : Index → FieldAt k} (h : record k x r P w) : p-2 ≤ r := by
  have : Fact p.Prime := ⟨q⟩
  by_contra! e
  exact embedded (different a) (moving a e) (incomplete a) (proper_subset q a)
    (irreducible q a) ((small q a).trans s) (fun i m => (limit q a i m).trans v) h

end
end Erdos1189.Barrier.Dial
