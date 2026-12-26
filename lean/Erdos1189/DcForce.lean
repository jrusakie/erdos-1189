import Erdos1189.DcRows
import Mathlib.Order.Interval.Finset.Nat

/-! Composition rules for the covering placement. Each substock
can force a condition on every avoiding word. -/
namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

def Forces (W : Stock) (P : Word → Prop) : Prop :=
  ∃ R : Loaded, FitsIn W R ∧ ∀ x, Valid x → Avoids R x → P x

variable {α β : Type} {W T : Stock} {P Q : Word → Prop}
    {p q a b k : ℕ} {S : Scope}

theorem Forces.imp (h : Forces W P) (e : ∀ x, Valid x → P x → Q x) : Forces W Q := by
  obtain ⟨R,r,g⟩ := h
  exact ⟨R,r,fun x v a => e x v (g x v a)⟩

theorem Forces.both (h : Forces W P) (k : Forces T Q) :
    Forces (W+T) (fun x => P x ∧ Q x) := by
  obtain ⟨R,r,g⟩ := h
  obtain ⟨Z,z,m⟩ := k
  exact ⟨R+Z,fit_add r z,fun x v a => ⟨g x v (avoid_add.mp a).1,m x v (avoid_add.mp a).2⟩⟩

theorem Forces.sum {s : Finset α} {U : α → Stock} {C : α → Word → Prop}
    (h : ∀ i ∈ s, Forces (U i) (C i)) :
    Forces (∑ i ∈ s, U i) (fun x => ∀ i ∈ s, C i x) := by
  unfold Forces at h
  choose! R hr e using h
  exact ⟨_,fit_sum hr,fun x v a i hi => e i hi x v (avoid_sum.mp a i hi)⟩

theorem Forces.can (h : Forces W (fun _ => False)) : Can W := by
  obtain ⟨R,r,g⟩ := h
  exact ⟨R,r,fun x v => by_contra (fun n => g x v n)⟩

theorem cover_points (S : Scope) (U : Finset α) (y : α → Word) {n : ℕ} (size : U.card ≤ n) :
    Forces (block S n) (fun x => ∀ i ∈ U, ¬Match S x (y i)) := by
  let L : Ink := U.val.map y
  refine ⟨paint S L,fit_block (by simpa [L] using size),?_⟩
  intro x _ a i hi
  exact avoid_paint.mp a (y i) (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)

theorem unary_below (p k : ℕ) (hp : 0 < p) :
    Forces (block {p} (p-k)) (fun x => x p < k) := by
  refine (cover_points {p} (Ico k p) (fun i _ => i) (n:=p-k) (by simp)).imp ?_
  intro x v h
  by_contra! e
  exact h (x p) (mem_Ico.mpr ⟨e,v p hp⟩) (match_one.mpr rfl)

theorem deny_pair (ne : p ≠ q) (a : ℕ) (U : Scope) {n : ℕ} (size : U.card ≤ n) :
    Forces (block {p,q} n) (fun x => x p = a → x q ∉ U) := by
  let y (b r : ℕ) := if r = p then a else b
  refine (cover_points {p,q} U y size).imp ?_
  intro x _ h e m
  exact h (x q) m (match_pair.mpr ⟨by simp [y,e],by simp [y,ne.symm]⟩)

theorem deny_slice (ne : p ≠ q) (a b k : ℕ) :
    Forces (block {p,q} (k-b)) (fun x => x p = a → x q < k → x q < b) := by
  refine (deny_pair ne a (Ico b k) (n:=k-b) (by simp)).imp ?_
  intro x _ h m e
  exact lt_of_not_ge (fun bad => h m (mem_Ico.mpr ⟨bad,e⟩))

theorem below_if (ne : p ≠ q) (hq : 0 < q) (a k : ℕ) :
    Forces (block {p,q} (q-k)) (fun x => x p = a → x q < k) :=
  (deny_slice ne a k q).imp fun _ v h m => h m (v q hq)

theorem zero_if (ne : p ≠ q) (hq : 0 < q) (a : ℕ) :
    Forces (block {p,q} (q-1)) (fun x => x p = a → x q = 0) :=
  (below_if ne hq a 1).imp fun _ _ h m => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h m))

theorem pair_surj [Inhabited β] (A : Finset α) (B : Finset β) (eq : A.card = B.card) :
    ∃ f : α → β, (∀ a ∈ A, f a ∈ B) ∧ (∀ b ∈ B, ∃ a ∈ A, f a = b) := by
  let e : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa using eq)
  let f (a : α) := if h : a ∈ A then (e ⟨a,h⟩).val else default
  refine ⟨f,fun a ha => ?_,fun b hb => ?_⟩
  · simp [f,ha]
  let a := e.symm ⟨b,hb⟩
  exact ⟨a.val,a.property,by simp [f,a]⟩

theorem multiset_zip (A : Multiset α) (B : Multiset β) (eq : A.card = B.card) :
    ∃ U : Multiset (α × β), U.map Prod.fst = A ∧ U.map Prod.snd = B := by
  induction A using Multiset.induction_on generalizing B with
  | empty =>
    have e : B = 0 := by simpa using eq.symm
    exact ⟨0,rfl,e.symm⟩
  | @cons a A ih =>
    induction B using Multiset.induction_on with
    | empty => simp at eq
    | cons b B _ =>
      obtain ⟨U,hu,hv⟩ := ih B (by simpa using eq)
      exact ⟨(a,b) ::ₘ U,by simp [hu],by simp [hv]⟩

end
end Erdos1189.Dense.Dc
