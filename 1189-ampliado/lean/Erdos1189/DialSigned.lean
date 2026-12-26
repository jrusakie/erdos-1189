import Erdos1189.DialShift
namespace Erdos1189.Barrier.Dial
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
open Erdos1189.Box Erdos1189.Low
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {ξ : K} {P : Collection}

/-! The depth obstruction also holds for arbitrary rational signed
vouchers, independently of sparsity, on every authorized subpool. -/
open Transport Transport.Direct

theorem denies [NeZero p] {t : ↥U → ZMod p} {a : ℕ → ℕ}
    {Q : Mask → Prop} [DecidablePred Q]
    (v : ∀ i ∈ D, 1 < i) (s : U ⊆ D) (q : Down Q) (h : Q U) (size : U.card ≤ k)
    (d : distinct t) (w : walks (period U) t r) (y : punctured (period U) t a) :
    ¬ Pattern.Signed (period D) k r D Q := by
  have u := fun i m => v i (s m)
  have f := sort_nodup U (· ≤ ·)
  have j := sort_toFinset U (· ≤ ·)
  have η := Complex.isPrimitiveRoot_exp _ (period_ne u)
  have e := blocked _ η u size (compatible η u d w y) f j
  apply shift v s q h _ _ (winning_relation ℂ f j _ e)
  rw [unit_value _ (initial _ _ _ d _)]
  exact one_ne_zero

theorem lower_signed (q : p.Prime) (a : 7 ≤ p) (s : 2*p*p ≤ k) (v : 2*p*p ≤ x)
    (z : Positive k P) (g : Pattern.Signed (period (pool x)) k r (pool x) (free P)) :
    p-2 ≤ r := by
  have : Fact p.Prime := ⟨q⟩
  by_contra! e
  have i := irreducible q a
  have t := proper_subset q a
  exact denies (pool_labels x) (t.1.trans (pool_mem i (fun j m => (limit q a j m).trans v)))
    (free_down P) (survivor z i t) ((card_le_card t.1).trans ((small q a).trans s))
    (different a) (moving a e) (incomplete a) g

theorem depth (y : 576 ≤ k) (v : k ≤ x) (z : Positive k P)
    (g : Pattern.Signed (period (pool x)) k r (pool x) (free P)) :
    Nat.sqrt k / 8 ≤ r := by
  obtain ⟨p,q,a,s,b⟩ := measure y
  exact b.trans (lower_signed q a s (s.trans v) z g)

theorem deletion (q : p.Prime) (a : 7 ≤ p) (r : ℕ)
    (g : Pattern.Signed (period (pack q a).family)
      ((pack q a).family.card-1) r (pack q a).family (fun _ => True)) : p-2 ≤ r := by
  have : Fact p.Prime := ⟨q⟩
  by_contra! e
  have t := proper_subset q a
  exact denies (pack q a).legal t.1 (fun _ _ _ b => b) trivial
    (Nat.le_sub_one_of_lt (card_lt_card t))
    (different a) (moving a e) (incomplete a) g

end
end Erdos1189.Barrier.Dial
