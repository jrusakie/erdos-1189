import Erdos1189.DcAvoid
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Specialization of the avoidance estimate to reassigned terminal copies.
Only prefixes with a nonempty projection inside X are imposed. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

abbrev Item := Σ _ : BandSet, Scope
abbrev Table := BandSet → Scope → Loaded

def Face (t : Data) (H : Scope) := H = ∅ ∨ ∃ v ∈ t.V, H ∈ prefixes t.F v
def Paid (t : Data) (r : Table) :=
  ∀ v ∈ t.V, ∀ S ∈ prefixes t.F v, FitsIn (t.U v S) (r v S)

def loadTest (t : Data) (r : Table) (H X : Scope) (A : ℕ → Scope) : Test Item where
  I := (t.V.sigma (fun v => prefixes t.F v)).filter fun i =>
    (i.2 \ H).Nonempty ∧ i.2 \ H ⊆ X
  X := X
  A := A
  u i := i.2 \ H
  L i := (r i.1 i.2).map Prod.snd

def bill (t : Data) (H : Scope) (i : Item) : ℝ :=
  ((∏ p ∈ i.2, t.d i.1 p : ℕ) : ℝ) / ∏ p ∈ i.2 \ H, ((p : ℝ) / (16 * (t.J : ℝ)))

variable {t : Data} {H X : Scope} {r : Table} {A : ℕ → Scope} {i : Item}

theorem Sound.J_pos (ht : t.Sound) : 0 < t.J := by
  have := ht.good.large
  rw [J]
  omega

theorem mem_test : i ∈ (t.loadTest r H X A).I ↔
    (i.1 ∈ t.V ∧ i.2 ∈ prefixes t.F i.1) ∧ (i.2 \ H).Nonempty ∧ i.2 \ H ⊆ X := by
  simp [loadTest]

theorem bill_pos (t : Data) (H : Scope) (i : Item) : 0 ≤ t.bill H i := by
  unfold bill
  positivity

theorem Sound.bill_bound (ht : t.Sound) (pay : t.Paid r) (sub : X ⊆ t.leaves)
    (wide : ∀ p ∈ X, p ≤ 8 * t.J * (A p).card)
    (hi : i ∈ (t.loadTest r H X A).I) :
    (2:ℝ)^(i.2 \ H).card * ((r i.1 i.2).map Prod.snd).card ≤
    t.bill H i * ((box (i.2 \ H) A).card : ℝ) := by
  obtain ⟨⟨hv,hs⟩,_,hx⟩ := mem_test.mp hi
  have jp : 0 < (t.J : ℝ) := Nat.cast_pos.mpr ht.J_pos
  have hp (p : ℕ) (h : p ∈ i.2 \ H) : 0 < (p : ℝ) := by
    have := ht.prime_size p (mem_union_left _ (sub (hx h)))
    exact Nat.cast_pos.mpr (by omega)
  have size : (2:ℝ)^(i.2 \ H).card *
       (∏ p ∈ i.2 \ H, ((p : ℝ) / (16 * (t.J : ℝ)))) ≤
       ∏ p ∈ i.2 \ H, ((A p).card : ℝ) := by
    rw [← prod_const,←prod_mul_distrib]
    apply prod_le_prod₀
    · exact fun _ _ => by positivity
    intro p h
    have a : (p : ℝ) ≤ 8 * (t.J : ℝ) * (A p).card := by exact_mod_cast wide p (hx h)
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have cnt := Multiset.card_le_card (pay _ hv _ hs)
  rw [Multiset.card_map,ht.quota _ hv _ hs] at cnt
  have cnt' : ((r i.1 i.2).card : ℝ) ≤ ((∏ p ∈ i.2, t.d i.1 p : ℕ) : ℝ) :=
    Nat.cast_le.mpr cnt
  have hd : 0 < ∏ p ∈ i.2 \ H, ((p : ℝ) / (16 * (t.J : ℝ))) :=
    prod_pos fun p h => div_pos (hp p h) (by positivity)
  rw [bill,Multiset.card_map,box_card,Nat.cast_prod (f:=fun p => (A p).card),div_mul_eq_mul_div,le_div_iff₀ hd]
  rw [mul_comm _ ((r i.1 i.2).card : ℝ),mul_assoc]
  exact mul_le_mul cnt' size (by positivity) (by positivity)

theorem Sound.avoid (ht : t.Sound) (pay : t.Paid r) (face : t.Face H)
    (sub : X ⊆ t.leaves) (wide : ∀ p ∈ X, p ≤ 8 * t.J * (A p).card) :
    ∃ x ∈ box X A, ∀ v ∈ t.V, ∀ S ∈ prefixes t.F v,
      (S \ H).Nonempty → S \ H ⊆ X → EmptyAt (S \ H) ((r v S).map Prod.snd) x := by
  have h : (t.loadTest r H X A).Budget (t.bill H) := by
    constructor
    · intro p hp
      have := ht.prime_size p (mem_union_left _ (sub hp))
      have wp := wide p hp
      change (A p).Nonempty
      apply card_pos.mp
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at wp
      omega
    · exact fun i hi => (mem_test.mp hi).2.2
    · exact fun i hi => (mem_test.mp hi).2.1
    · exact fun i _ => bill_pos t H i
    · exact fun i hi => ht.bill_bound pay sub wide hi
    intro p hp
    by_cases ph : p ∈ H
    · simp [loadTest,ph]
    let B := t.V.sigma fun v => (prefixes t.F v).filter (fun S => p ∈ S)
    have inc : ((t.loadTest r H X A).I.filter fun i => p ∈ (t.loadTest r H X A).u i) ⊆ B := by
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨⟨u,v⟩,_⟩ := mem_test.mp a
      exact mem_sigma.mpr ⟨u,mem_filter.mpr ⟨v,(mem_sdiff.mp b).1⟩⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg inc fun i _ _ => bill_pos _ _ _) ?_
    unfold B
    rw [sum_sigma]
    exact ht.loads H face p (sub hp) ph
  obtain ⟨x,hx,he⟩ := Test.simultaneous h
  exact ⟨x,hx,fun v hv S hS ne xs => he ⟨v,S⟩ (mem_test.mpr ⟨⟨hv,hS⟩,ne,xs⟩)⟩

end
end Erdos1189.Dense.Dc.Data
