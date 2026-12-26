import Erdos1189.Timeline
/-! Allocate every new representative at once. Fill any vacant places with
as yet unallocated complete rows. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}
variable {d b h c k : ℕ} {a : I → J → ℕ} {i : I} {x : J → ℕ}
variable {L : List J} {P Q X : ℕ → Finset I} {n l : ℕ}

theorem new_column (y : L.Nodup) (t : n < L.length) :
    L[n] ∉ seen L n := by
  intro u
  obtain ⟨i,m,e⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp u)
  have f : (⟨i,lt_of_lt_of_le m (min_le_right _ _)⟩ : Fin L.length) = ⟨n,t⟩ :=
    y.get_inj_iff.mp e
  have q : i = n := congrArg Fin.val f
  omega

theorem cap_step (y : Timeline D S U A d s b c h L P Q) (t : n < L.length) :
    capacity D (seen L (n+1)) = (P n).card + capacity D (seen L n) := by
  rw [seen_add t,capacity,sum_insert (new_column y.1 t),(y.2.2 n t).2.1.2.1]
  rfl

theorem mem_prior : i ∈ prior P n ↔ ∃ z < n, i ∈ P z := by
  simp [prior]

theorem prior_mono (e : n ≤ l) : prior P n ⊆ prior P l := by
  intro i h
  obtain ⟨z,u,p⟩ := mem_prior.mp h
  exact mem_prior.mpr ⟨z,u.trans_le e,p⟩

theorem available_mono (e : n ≤ l) :
    available S U A L P n ⊆ available S U A L P l := by
  apply union_subset_union (prior_mono e)
  intro i m
  obtain ⟨v,u⟩ := member_inside.mp m
  exact member_inside.mpr ⟨v,fun j g b => seen_mono e (u j g b)⟩

def Alloc (S : I → Finset J) (U : Finset J) (A : Finset I) (L : List J)
    (P X : ℕ → Finset I) (n : ℕ) :=
  ∀ r < n, X r ⊆ available S U A L P (r+1) ∧ Disjoint (X r) (prior X r) ∧
    (X r).card = (P r).card ∧ P r \ prior X r ⊆ X r

theorem allocated (z : Alloc S U A L P X n) :
    prior X n ⊆ available S U A L P n := by
  intro i p
  obtain ⟨r,h,g⟩ := mem_prior.mp p
  exact available_mono h ((z _ h).1 g)

theorem alloc_cost (y : Timeline D S U A d s b c h L P Q) (t : n ≤ L.length)
    (z : Alloc S U A L P X n) :
    (prior X n).card = capacity D (seen L n) := by
  induction n with
  | zero => simp [prior,seen,capacity]
  | succ n ih =>
    rw [prior_add,card_union_of_disjoint (z n (by omega)).2.1,cap_step y t,
      (z n (by omega)).2.2.1,ih (by omega) (fun r h => z r (by omega))]

theorem alloc_extend (z : Alloc S U A L P X n)
    (r : R ⊆ available S U A L P (n+1) \ prior X n)
    (e : R.card = (P n).card) (q : P n \ prior X n ⊆ R) :
    Alloc S U A L P (Function.update X n R) (n+1) := by
  intro t u
  have b : prior (Function.update X n R) t = prior X t := by
    refine biUnion_congr rfl fun i m => ?_
    have := mem_range.mp m
    exact Function.update_of_ne (show i ≠ n by omega) _ _
  rw [b]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with f|rfl
  · rw [Function.update_of_ne f.ne]
    exact z t f
  · rw [Function.update_self]
    exact ⟨r.trans sdiff_subset,disjoint_left.mpr fun _ m => (mem_sdiff.mp (r m)).2,e,q⟩

theorem alloc_exists (y : Timeline D S U A d s b c h L P Q)
    (t : n ≤ L.length) : ∃ X, Alloc S U A L P X n := by
  induction n with
  | zero => exact ⟨fun _ => ∅,by simp [Alloc]⟩
  | succ n ih =>
    obtain ⟨X,z⟩ := ih (by omega)
    have p : P n \ prior X n ⊆ available S U A L P (n+1) \ prior X n := by
      intro i m
      obtain ⟨g,b⟩ := mem_sdiff.mp m
      exact mem_sdiff.mpr ⟨mem_union_left _ (mem_prior.mpr ⟨n,by omega,g⟩),b⟩
    have q := stage_count (y.2.2 n t).2.2
    rw [cap_step y t] at q
    have b : (P n).card ≤ (available S U A L P (n+1) \ prior X n).card := by
      rw [card_sdiff_of_subset ((allocated z).trans (available_mono (Nat.le_succ n))),
        alloc_cost y (by omega) z]
      exact Nat.le_sub_of_add_le q
    obtain ⟨R,a,r,e⟩ := exists_subsuperset_card_eq p (card_le_card sdiff_subset) b
    exact ⟨_,alloc_extend z r e a⟩

end
end Erdos1189.Incidence
