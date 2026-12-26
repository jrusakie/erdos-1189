import Erdos1189.DcBox

/-! Avoidance on a finite product. Replacing the letters of a spoiling row
by arbitrary letters gives an injection into the larger set of survivors. -/
namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

structure Test (ι : Type) where
  I : Finset ι
  X : Scope
  A : ℕ → Scope
  u : ι → Scope
  L : ι → Ink

namespace Test
variable (b : Test ι)

def ok (T : Scope) : Finset Word :=
  (box b.X b.A).filter fun x => ∀ i ∈ b.I, b.u i ⊆ T → EmptyAt (b.u i) (b.L i) x

def fail (T : Scope) (i : ι) : Finset Word :=
  (b.ok T).filter fun x => ¬EmptyAt (b.u i) (b.L i) x

variable {b} {T S : Scope} {p : ℕ} {i : ι} {x y : Word}

theorem mem_ok : x ∈ b.ok T ↔ x ∈ box b.X b.A ∧
    ∀ i ∈ b.I, b.u i ⊆ T → EmptyAt (b.u i) (b.L i) x := mem_filter

theorem mem_fail : x ∈ b.fail T i ↔ x ∈ b.ok T ∧ ∃ y ∈ b.L i, Match (b.u i) x y := by
  simp [fail,EmptyAt]

theorem swap (k : b.u i ⊆ b.X) (hx : x ∈ b.ok T) (hy : y ∈ box (b.u i) b.A) :
    overlay (b.u i) y x ∈ b.ok (T \ b.u i) := by
  refine mem_ok.mpr ⟨overlay_mem k hy (mem_ok.mp hx).1,?_⟩
  intro j hj sub z hz eq
  have dis : Disjoint (b.u j) (b.u i) :=
    disjoint_left.mpr fun _ hp => (mem_sdiff.mp (sub hp)).2
  exact (mem_ok.mp hx).2 j hj (sub.trans sdiff_subset) z hz
    (match_trans (match_symm (overlay_off dis y x)) eq)

theorem loss (k : b.u i ⊆ b.X) (T : Scope) :
    (b.fail T i).card * (box (b.u i) b.A).card ≤
    (b.L i).card * (b.ok (T \ b.u i)).card := by
  choose! r hr using fun x (hx : x ∈ b.fail T i) => (mem_fail.mp hx).2
  let f : Word × Word → Word × Word :=
    fun a => (r a.1,overlay (b.u i) a.2 a.1)
  have e : (b.fail T i ×ˢ box (b.u i) b.A).card ≤
       ((b.L i).toFinset ×ˢ b.ok (T \ b.u i)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy⟩ := mem_product.mp h
      exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr (hr x hx).1,
          swap k (mem_fail.mp hx).1 hy⟩
    · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' eq
      obtain ⟨hx,hy⟩ := mem_product.mp h
      obtain ⟨hx',hy'⟩ := mem_product.mp h'
      obtain ⟨he,hc⟩ : r x = r x' ∧ overlay (b.u i) y x = overlay (b.u i) y' x' :=
        Prod.mk.inj eq
      apply Prod.ext
      · change x = x'
        funext q
        by_cases hq : q ∈ b.u i
        · exact ((hr x hx).2 q hq).trans ((congrFun he q).trans ((hr x' hx').2 q hq).symm)
        simpa [overlay,hq] using congrFun hc q
      · exact box_ext hy hy' fun q hq =>
          ((overlay_on _ y x q hq).symm.trans (congrFun hc q)).trans
            (overlay_on _ y' x' q hq)
  rw [card_product,card_product] at e
  exact e.trans (Nat.mul_le_mul_right _ (Multiset.toFinset_card_le _))

theorem loss_sum (T : Scope) (p : ℕ) (b : Test ι) :
    (b.ok T).card ≤ (b.ok (insert p T)).card +
      ∑ i ∈ b.I.filter (fun i => p ∈ b.u i), (b.fail T i).card := by
  let D := b.I.filter (fun i => p ∈ b.u i)
  have sub : b.ok T ⊆ b.ok (insert p T) ∪ D.biUnion (b.fail T) := by
    intro x hx
    by_cases h : x ∈ D.biUnion (b.fail T)
    · exact mem_union_right _ h
    refine mem_union_left _ (mem_ok.mpr ⟨(mem_ok.mp hx).1,?_⟩)
    intro i hi hu
    by_cases hp : p ∈ b.u i
    · by_contra hn
      exact h (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hp⟩,mem_filter.mpr ⟨hx,hn⟩⟩)
    apply (mem_ok.mp hx).2 i hi
    intro q hq
    exact (mem_insert.mp (hu hq)).resolve_left fun e => hp (e ▸ hq)
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

end Test
end
end Erdos1189.Dense.Dc
