import Erdos1189.WLower
import Erdos1189.BinaryFloor
/-! An arbitrary preceding prime order is allowed. At the final binary
layer use a new divisor other than the whole period and add the latter. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Erdos1189BBMST
open Count1189 (Path Many fresh_count finiteCounts)
variable {p t s k n j i : ℕ} {a b d : ℝ}
variable {P : ℕ} {x y : ℝ} {M : Finset ℕ}
def newRows (P p : ℕ) := (P*p).divisors \ P.divisors

theorem new_dvd (v : P ≠ 0) {m : ℕ} (h : m ∈ newRows P p) :
    m ∣ P*p ∧ ¬m ∣ P := by
  obtain ⟨z,r⟩ := mem_sdiff.mp h
  exact ⟨(Nat.mem_divisors.mp z).1,fun u => r (Nat.mem_divisors.mpr ⟨u,v⟩)⟩

theorem append_at (v : P ≠ 0) (h : Many P n x) (q : p.Prime)
    (b : Real.exp y ≤ (((newRows P p).card.choose (p-1)):ℝ)) :
    Many (P*p) (n+(p-1)) (x+y) := by
  apply h.step q ((newRows P p).powersetCard (p-1))
  · rwa [card_powersetCard]
  intro S m
  obtain ⟨r,t⟩ := mem_powersetCard.mp m
  exact ⟨t,fun _ l => new_dvd v (r l)⟩

theorem insert_anchor {A : Finset (Finset ℕ)}
    (z : Real.exp x ≤ A.card) (f : ∀ M ∈ A, Path P M ∧ M.card = n) (v : 1 < P)
    (u : ∀ M ∈ A, P ∉ M) :
    Real.exp x ≤ (irreducibleCount (n+1) : ℝ) := by
  let g (M : Finset ℕ) := insert P M
  have t : Set.InjOn g ↑A := by
    intro M m B b e
    have d (M : Finset ℕ) (k : M ∈ A) : (g M).erase P = M :=
      erase_insert (u _ k)
    exact (d _ m).symm.trans ((congrArg (fun T => T.erase P) e).trans (d _ b))
  have s : (↑(A.image g) : Set (Finset ℕ)) ⊆ {M | IsIrreducibleCoveringSet M ∧ M.card = n+1} := by
    intro B m
    obtain ⟨M,l,rfl⟩ := mem_image.mp m
    obtain ⟨a,c⟩ := f _ l
    exact ⟨a.anchored (u _ l) v,(card_insert_of_notMem (u _ l)).trans (by rw [c])⟩
  have l := Set.ncard_le_ncard s (finiteCounts _)
  rw [Set.ncard_coe_finset,card_image_of_injOn t] at l
  exact z.trans (Nat.cast_le.mpr l)

theorem finish_binary (v : 0 < P) (h : Many P n x) (f : 2 ≤ (newRows P 2).card) :
    Real.exp x ≤ (irreducibleCount (n+2) : ℝ) := by
  obtain ⟨d,m,t⟩ : ∃ d ∈ newRows P 2, d ≠ P*2 := by
    by_contra! p
    have q := card_le_card (show newRows P 2 ⊆ {P*2} from fun i a => mem_singleton.mpr (p i a))
    rw [card_singleton] at q
    omega
  obtain ⟨a,b⟩ := new_dvd v.ne' m
  obtain ⟨A,z,g⟩ := h
  have u (M) (l : M ∈ A) : d ∉ M := fun w => b ((g M l).1.dvd w)
  have e : Set.InjOn (fun M : Finset ℕ => insert d M) ↑A := by
    intro M r B s eq
    have d1 := erase_insert (u _ r)
    have d2 := erase_insert (u _ s)
    exact d1.symm.trans ((congrArg (fun T => T.erase d) eq).trans d2)
  apply insert_anchor (P:=P*2) (A:=A.image fun M => insert d M)
  · rwa [card_image_of_injOn e]
  · intro B r
    obtain ⟨M,l,rfl⟩ := mem_image.mp r
    obtain ⟨pa,c⟩ := g _ l
    have y : Path (P*2) (M ∪ {d}) := pa.step Nat.prime_two (by simp)
      (by simpa using And.intro a b)
    exact ⟨by simpa using y,(card_insert_of_notMem (u M l)).trans (by rw [c])⟩
  · omega
  · intro B r
    obtain ⟨M,l,rfl⟩ := mem_image.mp r
    intro j
    have q := (g _ l).1.dvd ((mem_insert.mp j).resolve_left t.symm)
    exact Nat.not_dvd_of_pos_of_lt v (by omega) q

end
end Erdos1189.Refined
