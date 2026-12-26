import Erdos1189.Rectangle
import Erdos1189.Escape
import Mathlib.Data.Fintype.EquivFin

/-! Complete rectangular blocks. Every path from the parent to a leaf
can be tested, including every row type along that path. -/
namespace Erdos1189.Box
open Finset
open scoped Classical
noncomputable section

abbrev Node (J I : Type) := Option (J ⊕ J × I)
abbrev Family (J I : Type) := Option (J ⊕ J ⊕ J × I)
variable {J I : Type}
def child (j : J) : Node J I := some (.inl j)
def leaf (u : J × I) : Node J I := some (.inr u)
def unitRow (j : J) : Family J I := some (.inl j)
def link (j : J) : Family J I := some (.inr (.inl j))
def ban (u : J × I) : Family J I := some (.inr (.inr u))

structure Group (J I : Type) where
  p : ℕ
  q : J → ℕ
  u : J × I → ℕ
  d : J × I → ℕ

namespace Group
variable [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]

def level (g : Group J I) : Node J I → ℕ
  | none => g.p
  | some (.inl j) => g.q j
  | some (.inr i) => g.u i

def plan (g : Group J I) : Plan (Node J I) (Family J I) where
  size := g.level
  scope := fun r => match r with
    | none => {none}
    | some (.inl j) => {child j}
    | some (.inr (.inl j)) => {none,child j}
    | some (.inr (.inr i)) => {child i.1,leaf i}
  quota := fun r => match r with
    | none => g.p - Fintype.card J
    | some (.inl j) => g.q j - (Fintype.card I + 1)
    | some (.inr (.inl _)) => 1
    | some (.inr (.inr i)) => g.u i - g.d i

structure Ready (g : Group J I) (R b : ℕ) : Prop where
  parent : Fintype.card J < g.p
  children : ∀ j, Fintype.card I < g.q j
  pos : ∀ u, 0 < g.d u
  room : ∀ u, 2 * (g.d u + 2) ≤ g.u u
  wide : ∀ u, 2 * (R+b) ≤ g.u u

def idNum {Z : Type} [Fintype Z] (i : Z) := (Fintype.equivFin Z i).val
theorem num_exists {Z : Type} [Fintype Z] {n : ℕ} (h : n < Fintype.card Z) :
    ∃ i : Z, n = idNum i := by
  obtain ⟨i,hi⟩ := (Fintype.equivFin Z).surjective ⟨n,h⟩
  exact ⟨i,(congrArg Fin.val hi).symm⟩

def central (g : Group J I) : Marks (Node J I) (Family J I)
  | none => mono none (Ico (Fintype.card J) g.p)
  | some (.inl j) => mono (child j) (Ico (Fintype.card I + 1) (g.q j))
  | some (.inr (.inl j)) => duo none (child j) {(idNum j,Fintype.card I)}
  | some (.inr (.inr i)) => duo (child i.1) (leaf i)
      ((Ico (g.d i) (g.u i)).image fun t => (idNum i.2,t))

theorem central_within (g : Group J I) : Within g.plan g.central := by
  rintro (_| (j| (j| i)))
  · exact (mono_le (none : Node J I) _).trans (by simp [plan])
  · exact (mono_le (child j : Node J I) _).trans (by simp [plan])
  · exact (duo_le (none : Node J I) (child j) _).trans (by simp [plan])
  · exact (duo_le (child i.1) (leaf i) _).trans (card_image_le.trans (by simp [plan]))

theorem directs {g : Group J I} {x : Vector (Node J I)} (hx : Valid g.plan.size x)
    (miss : ¬ Hits g.plan g.central x) :
    ∃ u, x (leaf u) < g.d u := by
  have hp : x none < Fintype.card J := by
    by_contra! h
    exact miss ⟨none,mono_hit (mem_Ico.mpr ⟨h,hx none⟩)⟩
  obtain ⟨j,hj⟩ := num_exists hp
  have hc : x (child j) < Fintype.card I := by
    by_contra! h
    rcases h.eq_or_lt with he|hl
    · apply miss
      refine ⟨link j,duo_hit (i:=none) (j:=child j) (x:=x) (by simp [child]) ?_⟩
      exact mem_singleton.mpr (Prod.ext hj he.symm)
    · exact miss ⟨unitRow j,mono_hit (mem_Ico.mpr ⟨hl,hx (child j)⟩)⟩
  obtain ⟨i,hi⟩ := num_exists hc
  refine ⟨(j,i),?_⟩
  by_contra! h
  apply miss
  refine ⟨ban (j,i),duo_hit (i:=child j) (j:=leaf (j,i)) (x:=x)
    (by simp [child,leaf]) ?_⟩
  exact mem_image.mpr ⟨_,mem_Ico.mpr ⟨h,hx (leaf (j,i))⟩,Prod.ext hi.symm rfl⟩

abbrev Loads (J I : Type) := Marks (Node J I) (Family J I)

def Trail (g : Group J I) (M : Loads J I) (z : J × I) : Prop :=
  (M none).card = g.plan.quota none ∧
  (M (unitRow z.1)).card = g.plan.quota (unitRow z.1) ∧
  (M (link z.1)).card = g.plan.quota (link z.1) ∧
  (M (ban z)).card = g.plan.quota (ban z)

def word (p : ℕ) (a : J → ℕ) (x : J × I → ℕ) : Vector (Node J I)
  | none => p
  | some (.inl j) => a j
  | some (.inr i) => x i

theorem point {g : Group J I} {R b : ℕ} (ready : g.Ready R b) (M : Loads J I)
    (wm : Within g.plan M) (z : J × I) :
    ∃ (p : ℕ) (a : J → ℕ) (X : J × I → Finset ℕ), g.d z ≤ (X z : Finset ℕ).card ∧
      (¬ g.Trail M z → g.d z < (X z).card) ∧ (∀ u, u ≠ z → R+b ≤ (X u).card) ∧
      ∀ x, (∀ u, x u ∈ X u) → Valid g.plan.size (word p a x) ∧
        ¬ Hits g.plan M (word p a x) := by
  let P := avail g.p none (M none)
  let C j := avail (g.q j) (child j) (M (unitRow j))
  let L j := (M (link j)).image fun w => (w none,w (child j))
  let S (j : J) (i : I) := range (g.u (j,i))
  let B (j : J) (i : I) := (M (ban (j,i))).image fun w => (w (child j),w (leaf (j,i)))
  let D (j : J) (i : I) := g.d (j,i) +
    if (M (ban (j,i))).card < g.u (j,i) - g.d (j,i) then 1 else 0
  have psize : g.p ≤ P.card + (M none).card := avail_le _ _ _
  have csize (j) : g.q j ≤ (C j).card + (M (unitRow j)).card := avail_le _ _ _
  have wp : (M none).card ≤ g.p - Fintype.card J := wm _
  have wc (j) : (M (unitRow j)).card ≤ g.q j - (Fintype.card I + 1) := wm _
  have wl (j) : (M (link j)).card ≤ 1 := wm _
  have wb (u) : (M (ban u)).card ≤ g.u u - g.d u := wm _
  have cap (j i) : (B j i).card + D j i ≤ (S j i).card := by
    have le : (B j i).card ≤ (M (ban (j,i))).card := card_image_le
    simp only [D,S,card_range]
    have := ready.room (j,i)
    have := wb (j,i)
    split <;> omega
  have linkBound (j) : (L j).card ≤ (M (link j)).card := card_image_le
  have lone j := (linkBound j).trans (wl j)
  have childroom (j : J) : (univ : Finset I).card < (C j).card := by
    rw [card_univ]
    have := csize j
    have := wc j
    have := ready.children j
    omega
  have headroom : Fintype.card J ≤ P.card := by have := ready.parent; omega
  let gain := if Fintype.card J < P.card ∨ Fintype.card I + (L z.1).card < (C z.1).card
    then 1 else 0
  have space : 2 * (D z.1 z.2 + gain) ≤ (S z.1 z.2).card := by
    have := ready.room z
    simp only [D,gain,S,Prod.mk.eta,card_range]
    split <;> split <;> omega
  have slack : gain = 0 ∨ Fintype.card J < P.card ∨
      (univ : Finset I).card + (L z.1).card < (C z.1).card := by
    unfold gain
    rw [card_univ]
    split <;> tauto
  obtain ⟨p,hp,a,ha,others,targ⟩ := Ensamblar.pointed P C L (fun _ => univ)
    S B D z.1 z.2 (mem_univ _) cap lone childroom headroom gain space slack
  let X (u : J × I) := S u.1 u.2 \ Aislar.lost (B u.1 u.2) (a u.1) (S u.1 u.2)
  change D z.1 z.2 + gain ≤ (X z).card at targ
  refine ⟨p,a,X,?_,?_,?_,?_⟩
  · simp only [D,Prod.mk.eta] at targ
    omega
  · have := csize z.1
    have := wc z.1
    have := linkBound z.1
    have := wl z.1
    have := wb z
    have := ready.parent
    have := ready.children z.1
    simp only [Trail,unitRow,link,ban,plan] at *
    simp only [D,gain,Prod.mk.eta,ban] at targ
    split at targ <;> split at targ <;> omega
  · rintro ⟨j,i⟩ ne
    have h := others j i (mem_univ _) ne
    have := ready.wide (j,i)
    change (S j i).card ≤ 2*(X (j,i)).card at h
    simp only [S,card_range] at h
    change R + b ≤ (X (j,i)).card
    omega
  intro x hx
  constructor
  · rintro (_| (j|u))
    · exact mem_range.mp (mem_sdiff.mp hp).1
    · exact mem_range.mp (mem_sdiff.mp (ha j).1).1
    · exact mem_range.mp (mem_sdiff.mp (hx u)).1
  · rintro ⟨(_| (j| (j|u))),hit⟩
    · exact (mem_sdiff.mp hp).2 ((one (x:=word p a x) (i:=none)).mp hit)
    · exact (mem_sdiff.mp (ha j).1).2 ((one (x:=word p a x) (i:=child j)).mp hit)
    · exact (ha j).2 ((two (x:=word p a x) (i:=none) (j:=child j)).mp hit)
    · have h := mem_sdiff.mp (hx u)
      exact h.2 (mem_filter.mpr ⟨h.1,(two (x:=word p a x) (i:=child u.1) (j:=leaf u)).mp hit⟩)

end Group
end
end Erdos1189.Box
