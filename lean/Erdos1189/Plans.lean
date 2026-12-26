import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! A row type has a support and a supply. A placement may give
independent marks to every copy. Coincident marks can only waste supply. -/
namespace Erdos1189.Box
open Finset
open scoped Classical
noncomputable section

abbrev Vector (V : Type) := V → ℕ
abbrev Marks (V R : Type) := R → Finset (Vector V)

structure Plan (V R : Type) where
  size : V → ℕ
  scope : R → Finset V
  quota : R → ℕ

variable {V R W T : Type}
def Valid (q : V → ℕ) (x : Vector V) := ∀ i, x i < q i
def Agrees (U : Finset V) (x a : Vector V) := ∀ i ∈ U, x i = a i
def Within (P : Plan V R) (M : Marks V R) := ∀ r, (M r).card ≤ P.quota r
def Hits (P : Plan V R) (M : Marks V R) (x : Vector V) :=
  ∃ r, ∃ a ∈ M r, Agrees (P.scope r) x a
def Covers (P : Plan V R) (M : Marks V R) := ∀ x, Valid P.size x → Hits P M x
def Can (P : Plan V R) := ∃ M, Within P M ∧ Covers P M
def Needs (P : Plan V R) :=
  ∀ M, Within P M → Covers P M → ∀ r, (M r).card = P.quota r
def Critical (P : Plan V R) := Can P ∧ Needs P

def total [Fintype R] (P : Plan V R) := ∑ r, P.quota r

theorem shrink {P : Plan V R} {M : Marks V R} (h : Needs P)
    (w : Within P M) {r : R} (e : (M r).card < P.quota r) :
    ∃ x, Valid P.size x ∧ ¬ Hits P M x := by
  by_contra! hh
  exact e.ne (h M w hh r)

theorem one {U : Finset (Vector V)} {i : V} {x : Vector V} :
    (∃ a ∈ U, Agrees {i} x a) ↔ x i ∈ U.image (fun a => a i) := by
  simp [Agrees,eq_comm]

theorem two [DecidableEq V] {U : Finset (Vector V)} {i j : V} {x : Vector V} :
    (∃ a ∈ U, Agrees {i,j} x a) ↔ (x i,x j) ∈ U.image (fun a => (a i,a j)) := by
  simp [Agrees]
  grind

def mono (_i : V) (A : Finset ℕ) : Finset (Vector V) := A.image fun a _ => a
def duo (i _j : V) (A : Finset (ℕ × ℕ)) : Finset (Vector V) :=
  A.image fun z v => if v = i then z.1 else z.2

theorem mono_le (i : V) (A : Finset ℕ) : (mono i A).card ≤ A.card := card_image_le
theorem duo_le (i j : V) (A : Finset (ℕ × ℕ)) : (duo i j A).card ≤ A.card := card_image_le

theorem mono_hit {i : V} {A : Finset ℕ} {x : Vector V} (h : x i ∈ A) :
    ∃ a ∈ mono i A, Agrees {i} x a := by
  exact ⟨_,mem_image.mpr ⟨_,h,rfl⟩,by simp [Agrees]⟩
theorem duo_hit [DecidableEq V] {i j : V} {A : Finset (ℕ × ℕ)} {x : Vector V} (ne : j ≠ i)
    (h : (x i,x j) ∈ A) : ∃ a ∈ duo i j A, Agrees {i,j} x a := by
  exact ⟨_, mem_image.mpr ⟨_,h,rfl⟩,by simp [Agrees,ne]⟩

/-- Replace one copy of r₀ by a disjoint plan. -/
def graft (P : Plan V R) (Q : Plan W T) (r₀ : R) : Plan (V ⊕ W) (R ⊕ T) where
  size := Sum.elim P.size Q.size
  scope := Sum.elim (fun r => (P.scope r).image Sum.inl)
    (fun t => (P.scope r₀).image Sum.inl ∪ (Q.scope t).image Sum.inr)
  quota := Sum.elim (fun r => P.quota r - if r = r₀ then 1 else 0) Q.quota

def left (a : Vector (V ⊕ W)) : Vector V := fun i => a (.inl i)
def right (a : Vector (V ⊕ W)) : Vector W := fun j => a (.inr j)

theorem join_valid {P : Plan V R} {Q : Plan W T} (r₀ : R)
    {x : Vector V} {y : Vector W} (hx : Valid P.size x) (hy : Valid Q.size y) :
    Valid (graft P Q r₀).size (Sum.elim x y) := by
  rintro (i|j)
  · exact hx i
  · exact hy j

theorem graft_can {P : Plan V R} {Q : Plan W T} {r₀ : R}
    (cp : Critical P) (cq : Can Q) (pos : 0 < P.quota r₀) :
    Can (graft P Q r₀) := by
  obtain ⟨M,wm,cm⟩ := cp.1
  obtain ⟨N,wn,cn⟩ := cq
  obtain ⟨a,ha⟩ := card_pos.mp (pos.trans_eq (cp.2 M wm cm r₀).symm)
  let A (r : R) := if r = r₀ then (M r).erase a else M r
  let L : Marks (V ⊕ W) (R ⊕ T) := Sum.elim
    (fun r => (A r).image fun b => Sum.elim b (fun _ => 0))
    (fun t => (N t).image fun c => Sum.elim a c)
  refine ⟨L,?_,?_⟩
  · rintro (r|t)
    · apply card_image_le.trans
      change (A r).card ≤ P.quota r - if r = r₀ then 1 else 0
      by_cases h : r = r₀
      · subst r
        simp [A,ha,card_erase_of_mem,cp.2 M wm cm]
      · simpa [A,h] using wm r
    · exact card_image_le.trans (wn t)
  intro x hx
  obtain ⟨r,b,hb,hit⟩ := cm (left x) (fun i => hx (.inl i))
  by_cases inA : b ∈ A r
  · refine ⟨.inl r,_,mem_image.mpr ⟨b,inA,rfl⟩,?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hit i hi
  have hr : r = r₀ := by
    by_contra he
    exact inA (by simpa [A,he] using hb)
  subst r
  have he : b = a := by
    by_contra ne
    exact inA (by simpa [A,ne] using hb)
  subst b
  obtain ⟨t,c,hc,h⟩ := cn (right x) (fun j => hx (.inr j))
  refine ⟨.inr t,_,mem_image.mpr ⟨c,hc,rfl⟩,?_⟩
  intro v hv
  rcases mem_union.mp hv with u|u
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp u
    exact hit i hi
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp u
    exact h j hj

theorem graft_needs {P : Plan V R} {Q : Plan W T} {r₀ : R}
    (cp : Needs P) (cq : Needs Q) (pos : 0 < P.quota r₀)
    (someQ : ∃ t, 0 < Q.quota t) : Needs (graft P Q r₀) := by
  intro M wm cm
  let A (r : R) := (M (.inl r)).image left
  have ba (r : R) : (A r).card ≤ P.quota r - if r = r₀ then 1 else 0 :=
    card_image_le.trans (wm (.inl r))
  have aw : Within P A := fun r => (ba r).trans (Nat.sub_le _ _)
  have miss : (A r₀).card < P.quota r₀ := by
    have := ba r₀
    rw [ite_eq_left rfl] at this
    omega
  obtain ⟨x₀,h₀,n₀⟩ := shrink cp aw miss
  let G (x : Vector V) (t : T) := (M (.inr t)).filter fun a => Agrees (P.scope r₀) x (left a)
  have eqG (x) (hx : Valid P.size x) (no : ¬ Hits P A x) (t : T) :
      G x t = M (.inr t) ∧ (M (.inr t)).card = Q.quota t := by
    let B (i : T) := (G x i).image right
    have le (i : T) : (G x i).card ≤ (M (.inr i)).card := card_filter_le _ _
    have bw : Within Q B := fun i =>
      card_image_le.trans ((le i).trans (wm (.inr i)))
    have hh : Covers Q B := by
      intro y hy
      obtain ⟨r,a,ha,e⟩ := cm _ (join_valid (P:=P) (Q:=Q) r₀ hx hy)
      cases r with
      | inl r =>
        apply False.elim
        apply no
        refine ⟨r,left a,mem_image.mpr ⟨a,ha,rfl⟩,fun i hi => ?_⟩
        exact e (.inl i) (mem_image.mpr ⟨i,hi,rfl⟩)
      | inr i =>
        have hg : a ∈ G x i :=
          mem_filter.mpr ⟨ha,fun v hv => e (.inl v) (mem_union_left _ (mem_image.mpr ⟨v,hv,rfl⟩))⟩
        exact ⟨i,right a,mem_image.mpr ⟨a,hg,rfl⟩,fun v hv =>
          e (.inr v) (mem_union_right _ (mem_image.mpr ⟨v,hv,rfl⟩))⟩
    have h1 : Q.quota t ≤ (G x t).card := (cq B bw hh t).symm.le.trans card_image_le
    have h2 : (M (.inr t)).card ≤ Q.quota t := wm _
    exact ⟨eq_of_subset_of_card_le (filter_subset _ _) (h2.trans h1),
      le_antisymm h2 (h1.trans (le t))⟩
  obtain ⟨t,ht⟩ := someQ
  obtain ⟨a,ha⟩ := card_pos.mp (ht.trans_eq (eqG x₀ h₀ n₀ t).2.symm)
  let F (r : R) := if r = r₀ then insert (left a) (A r) else A r
  have fw : Within P F := by
    intro r
    by_cases hr : r = r₀
    · subst r
      simp only [F,ite_true]
      exact (card_insert_le _ _).trans miss
    · simpa [F,hr] using aw r
  have fc : Covers P F := by
    intro x hx
    by_cases h : Hits P A x
    · obtain ⟨i,b,hb,e⟩ := h
      refine ⟨i,b,?_,e⟩
      unfold F
      split
      · exact mem_insert_of_mem hb
      · exact hb
    · have hag : a ∈ G x t := (eqG x hx h t).1.symm ▸ ha
      exact ⟨r₀,left a,by simp [F],(mem_filter.mp hag).2⟩
  rintro (r|u)
  · apply le_antisymm (wm _)
    change P.quota r - (if r = r₀ then 1 else 0) ≤ (M (.inl r)).card
    have h1 : (A r).card ≤ (M (.inl r)).card := card_image_le
    have h2 := cp F fw fc r
    by_cases hr : r = r₀
    · simp only [F,hr,ite_true] at h2 ⊢
      subst r
      have := card_insert_le (left a) (A r₀)
      omega
    · simp only [F,hr,ite_false,Nat.sub_zero] at h2 ⊢
      exact h2.symm.le.trans h1
  · exact (eqG x₀ h₀ n₀ u).2

theorem graft_critical {P : Plan V R} {Q : Plan W T} {r₀ : R}
    (cp : Critical P) (cq : Critical Q) (pos : 0 < P.quota r₀)
    (someQ : ∃ t, 0 < Q.quota t) : Critical (graft P Q r₀) :=
  ⟨graft_can cp cq.1 pos, graft_needs cp.2 cq.2 pos someQ⟩

theorem graft_total [Fintype R] [Fintype T] (P : Plan V R) (Q : Plan W T) (r₀ : R)
    (pos : 0 < P.quota r₀) :
    total (graft P Q r₀) + 1 = total P + total Q := by
  simp only [total,graft,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [Nat.add_right_comm]
  congr 1
  have e : ∑ r : R, (if r = r₀ then 1 else 0 : ℕ) = 1 := by simp
  calc
    _ = _ + ∑ r : R, (if r = r₀ then 1 else 0 : ℕ) := by rw [e]
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ => Nat.sub_add_cancel ?_
      split
      · subst r; exact pos
      · exact Nat.zero_le _
end
end Erdos1189.Box
