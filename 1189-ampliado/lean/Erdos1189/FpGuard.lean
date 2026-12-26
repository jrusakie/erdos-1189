import Erdos1189.FpPrune

/-! The three cases for queried upper endpoints also hold
inside each binary subdivision, including its right branches. -/
namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}
variable {f : Probe}

namespace Fp

def policy (k q b : ℕ) (G D : Mask) : Prop :=
  scarce q b D → edge k < G.card ∨ G ⊆ Icc 2 (cutoff k)

theorem policy.subset (a : policy k q b G D) (s : A ⊆ D) :
    policy k q b G A := by
  intro u
  exact a (lt_of_le_of_lt (card_le_card (sdiff_subset_sdiff Subset.rfl s)) u)

theorem policy_node (p : Short q b) (e : b ≤ cutoff k) (t : FixedTest f)
    (v : ∀ i ∈ D, 1 < i) (h : k ≤ D.card) (z : (node f k D).1 = some G) :
    policy k q b G D := by
  intro r
  rcases lt_or_ge (edge k) D.card with a|a
  · have eq : G = D := by simpa [node,a] using z.symm
    exact .inl (eq.symm ▸ a)
  rw [small_step p e t v h a r z]
  exact .inr inter_subset_right

theorem strong_erase {d : ℕ} (a : policy k q b G D) (u : strong k q b U D)
    (v : ∀ i ∈ D, 1 < i) (y : yes G D = true)
    (t : d ∈ D) (g : ∃ i ∈ G, d ∣ i) (h : D.card ≠ k) :
    strong k q b U (D.erase d) := by
  have r := card_erase_add_one t
  refine ⟨by have := u.1; omega,fun z => ?_⟩
  have z' : scarce q b D :=
    lt_of_le_of_lt (card_le_card (sdiff_subset_sdiff Subset.rfl (erase_subset ..))) z
  rcases a z' with l|l
  · right
    have hg := (yes_iff.mp y).card
    have x := le_card_sdiff (t:=D.erase d) (s:=Icc 2 (cutoff k))
    have m : (Icc 2 (cutoff k)).card ≤ cutoff k := low_card Subset.rfl
    unfold edge at l
    omega
  obtain ⟨i,w,dv⟩ := g
  obtain ⟨p,c⟩ := mem_Icc.mp (l w)
  have pd : d ∈ Icc 2 (cutoff k) :=
    mem_Icc.mpr ⟨v d t,(Nat.le_of_dvd (by omega : 0 < i) dv).trans c⟩
  rcases u.2 z' with j|j
  · left
    intro x hx
    by_cases qx : x = d
    · exact qx.symm ▸ pd
    obtain ⟨xu,xn⟩ := mem_sdiff.mp hx
    exact j (mem_sdiff.mpr ⟨xu,fun f => xn (mem_erase.mpr ⟨qx,f⟩)⟩)
  · right
    refine j.trans (card_le_card ?_)
    intro x hx
    obtain ⟨xu,xn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun f => xn (f.symm ▸ pd),xu⟩,xn⟩

end Fp

end
end Erdos1189.Fixed
