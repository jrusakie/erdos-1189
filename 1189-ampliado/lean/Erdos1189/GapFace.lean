import Erdos1189.GapPin
namespace Erdos1189.RankGap
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open scoped Classical
variable {F G : List Col} {E : List Mask} {f : Mask → Col} {Q : Mask → Prop}

/-! The unit column at the indicated row survives precisely when its
support wins. Evaluating a winning placement separates that column
from all the other marked columns of this degree. -/

def point (S : Mask) : Col := [(pin S,1)]

theorem parsed (K Z : Type) [Field K] (S : Mask) :
    parse K Z (point S) = cell (pin S) [] := by
  rw [point,parse,parse,add_zero,Rat.cast_one,one_smul]

def dual (K : Type) [Field K] (L : ℕ) (F : List Col) (U : Mask) (k : ℕ)
    (f : Mask → Col) (S : Mask) :=
  ∃ l : Form K L, (∀ a ∈ F, l (parse K _ a) = 0) ∧ l (parse K _ (f S)) ≠ 0 ∧
    ∀ T ∈ U.powersetCard k, T ≠ S → l (parse K _ (f T)) = 0

theorem absent (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (l : ∀ i ∈ U, i ≤ m+2) (t : k ≤ m) (y : S ∈ U.powersetCard k)
    (q : ¬ IsCoveringSet S) :
    parse K ↥(range (period U)) (point S) ∈ space K _ (table U k (m+1)) := by
  rw [parsed]
  obtain ⟨s,c⟩ := mem_powersetCard.mp y
  by_contra e
  obtain ⟨f,n,w⟩ := (separator K _ _ (period U)).mp e
  have a : ZeroOn (period U) k (m+1) (U.sort (· ≤ ·)) f :=
    fun b h => w _ (List.mem_map.mpr ⟨b,h,rfl⟩)
  have z : Highest (period U) k (m+1) (U.sort (· ≤ ·)).toFinset f (pin S) := by
    rw [sort_toFinset]
    exact ⟨inside v l s c.le,n,fun e b _ => by rw [support v s,c]; exact b.1.2⟩
  have p := highest_wins η v (sort_toFinset _ _).subset t (sort_nodup _ _) a z
  rw [support v s] at p
  exact q p

theorem separates (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (y : S ∈ U.powersetCard k) (p : IsCoveringSet S) (r : ℕ) :
    dual K (period U) (table U k r) U k point S := by
  obtain ⟨s,c⟩ := mem_powersetCard.mp y
  have e := sort_toFinset U (· ≤ ·)
  obtain ⟨f,h,q⟩ := placement_rows η v e.subset (sort_nodup _ _) (s.trans e.symm.subset) p c.le r
  refine ⟨f,?_,?_,?_⟩
  · intro a m
    obtain ⟨b,g,rfl⟩ := List.mem_map.mp m
    exact h b g
  · rw [parsed,q,support v s]
  intro T a n
  obtain ⟨u,d⟩ := mem_powersetCard.mp a
  by_contra g
  rw [parsed] at g
  have w := (q _).mp g
  rw [support v u] at w
  exact n (eq_of_subset_of_card_le w (c.trans d.symm).le)

end Erdos1189.RankGap
