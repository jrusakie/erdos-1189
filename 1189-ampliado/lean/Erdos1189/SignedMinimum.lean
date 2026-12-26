import Erdos1189.SparseAlphabet
import Erdos1189.Unbranched
/-! A pair of signed obstructions, accompanied only by positive witnesses. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Grid Transport Transport.Direct Erdos1189.Row
variable {A B C G W : Mask} {P F : Collection} {x : ℕ}

theorem blank (p : Positive k P) : free P ∅ := by
  apply conflicts_free.mpr
  rintro ⟨C,m,g⟩
  have t := g.card
  rw [card_empty] at t
  exact (card_pos.mpr (p _ m).1.nonempty).not_ge t

theorem excludes (p : Positive k P)
    (s : Signed (period (pool x)) k r (pool x) (free P)) :
    ∀ i ∈ largestModulus k, x < i :=
  certifies p ((deadline (blank p)).mp s)

theorem lower_record : (∀ i ∈ largestModulus k, x < i) ↔
    ∃ P, Positive k P ∧ Signed (period (pool x)) k (k+1) (pool x) (free P) := by
  constructor
  · intro l
    obtain ⟨F,z⟩ := finite_rep k x
    have q := short_ok z Subset.rfl
    refine ⟨_,q,(exhaustive (pool_labels _) (free_down _) (blank q)).mpr ?_⟩
    rintro ⟨A,u,b,h,w⟩
    have t := (short_iff (filter_subset _ _) z u).not.mp (conflicts_free.mp h)
    have e : A.card = k :=
      b.eq_of_not_lt (fun v => t ⟨A,Subset.rfl,v,w⟩)
    have c : IsIrreducibleCoveringSet A :=
      ⟨w,fun B y a => t ⟨B,y.1,(card_lt_card y).trans_eq e,a⟩⟩
    exact (l _ ⟨A,c,e,at_height w.nonempty⟩).not_ge (height_le (within ⟨u,b,w⟩).2.2)
  rintro ⟨P,p,h⟩
  exact excludes p h

theorem genuine (w : IsCoveringSet A) (c : A.card = k)
    (s : Signed (period A) (k-1) r A (fun _ => True)) : IsIrreducibleCoveringSet A := by
  refine ⟨w,fun B h t => ?_⟩
  exact Pattern.denies w.1 (fun _ _ _ a => a) s
    ⟨B,h.1,Nat.le_sub_one_of_lt ((card_lt_card h).trans_eq c),trivial,t⟩

theorem deletion_record (w : IsIrreducibleCoveringSet A) (c : A.card = k) :
    Signed (period A) (k-1) k A (fun _ => True) := by
  have g : 0 < k := (card_pos.mpr w.1.nonempty).trans_eq c
  have e : k-1+1 = k := by omega
  suffices Signed (period A) (k-1) (k-1+1) A (fun _ => True) by rwa [e] at this
  apply (exhaustive w.1.1 (fun _ _ _ a => a) trivial).mpr
  rintro ⟨B,s,h,_,t⟩
  exact w.2 _ ⟨s,fun v => by have := card_le_card v; omega⟩ t

theorem pair (w : IsCoveringSet A) (c : A.card = k) (t : height A = n)
    (h : Signed (period A) (k-1) r A (fun _ => True)) (p : Positive k P)
    (s : Signed (period (pool (n-1))) k m (pool (n-1)) (free P)) :
    IsLeast (largestModulus k) n := by
  subst n
  refine ⟨⟨A,genuine w c h,c,at_height w.nonempty⟩,fun i g => ?_⟩
  have := excludes p s i g
  omega

theorem exact_minimum : IsLeast (largestModulus k) n ↔
    ∃ A P, IsCoveringSet A ∧ A.card = k ∧ height A = n ∧
      Signed (period A) (k-1) k A (fun _ => True) ∧ Positive k P ∧
      Signed (period (pool (n-1))) k (k+1) (pool (n-1)) (free P) := by
  constructor
  · rintro ⟨⟨A,w,c,t⟩,l⟩
    have b : 1 < n := w.1.1 _ t.1
    obtain ⟨P,p,q⟩ := (lower_record (k:=k) (x:=n-1)).mp (fun i h => by have := l h; omega)
    exact ⟨A,P,w.1,c,(at_height w.1.nonempty).unique t,deletion_record w c,p,q⟩
  rintro ⟨_,_,w,c,t,h,p,s⟩
  exact pair w c t h p s

end
end Erdos1189.Pattern
