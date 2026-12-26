import Erdos1189.KaEquip

namespace Erdos1189.Dense.Ka
open Finset Filter Dc Kc
open scoped Classical
noncomputable section

theorem order_set {R : Scope} {s : ℕ} (e : R.card = s) :
    ∃ U : ℕ → ℕ, (∀ i < s, U i ∈ R) ∧ (∀ i < s, ∀ j < s, U i = U j → i = j) ∧
      (∑ i ∈ range s, U i) = ∑ p ∈ R, p := by
  let U := fun i : ℕ => if hi : i < s then R.orderEmbOfFin e ⟨i,hi⟩ else 0
  have mem (i) (hi : i < s) : U i ∈ R := by
    rw [show U i = _ from dite_eq_left hi]
    exact R.orderEmbOfFin_mem e _
  have inj (i) (hi : i < s) (j) (hj : j < s) (eq : U i = U j) : i = j := by
    simp only [U,dite_eq_left hi,dite_eq_left hj] at eq
    exact congrArg Fin.val ((R.orderEmbOfFin e).injective eq)
  have f : Set.InjOn U (range s) := fun _ hi _ hj => inj _ (mem_range.mp hi) _ (mem_range.mp hj)
  have image : (range s).image U = R := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun _ hi => mem _ (mem_range.mp hi)))
    (by rw [card_image_of_injOn f,card_range,e])
  refine ⟨U,mem,inj,?_⟩
  exact (sum_image (f:=id) f).symm.trans (congrArg (fun S : Scope => ∑ p ∈ S, p) image)

variable {n D L Z : ℕ} {V : Pattern} {F : ℕ → Scope}
    {M R : Scope} {B : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {ε : ℝ}

theorem join (h : Km.Large D n) (u : Km.Supply n D (D^3) V F m ε)
    (z : Kl.Input D n V.card M R) (bb : BSupply n D B)
    (l : Rig.Bounds n L 4 5) (g : Rig.Bounds n Z 4 5) (lg : L ≠ Z)
    {G A} (ag : TypeSupply n D V G A) :
    ∃ a : Selector, (Rig.mk (regLayout n D V F M R B L Z) m B G A).Placed a := by
  let r := Rig.mk (regLayout n D V F M R B L Z) m B G A
  have h0 : r.z.M = M := registers_eq
  have hr : r.SetUp := by
    refine ⟨admissible h u z bb l g,u.grid,bb,ag,?_,(h.prep u.few).1,u.avg,h.load u.few⟩
    exact fun p hp => mem_union_left _ (mem_union_right R hp)
  have ne : r.z.V.Nonempty := card_pos.mp ((by decide : 0 < 3).trans_le u.several)
  obtain ⟨q,hq⟩ := card_pos.mp ((by decide : 0 < 2).trans_le (hr.valid.two_marks ne))
  obtain ⟨U,ui,uj,us⟩ := order_set z.card
  obtain ⟨T,ts,tn⟩ := h.switches
  refine ⟨⟨L,Z,T 0,T,U,q⟩,hr,u.several,hq,l,g,lg,?_,?_,rfl,ts,tn,?_,uj,?_⟩
  · exact mem_union_right _ (mem_insert_self ..)
  · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  · intro i hi
    have e := ui i hi
    change U i ∈ r.z.M ∧ U i ∈ excluded D L Z R B ∧ 2*V.card < U i
    rw [h0]
    refine ⟨z.sub e,mem_union_left _ (mem_union_left _ e),?_⟩
    have x : 1 ≤ D^3 := pow_pos h.pos _
    refine lt_of_le_of_lt ?_ (z.large _ e)
    exact Nat.mul_le_mul (by omega) (by omega)
  · intro p hp
    change V.card + ∑ i ∈ range V.card, U i < p
    rw [us]
    apply z.sep
    have ps : p ∈ r.z.M := r.z.Qsub hp
    rw [h0] at ps
    exact mem_sdiff.mpr ⟨ps,fun x => hr.valid.Qfree hp (mem_union_left _ (mem_union_left _ x))⟩

end
end Erdos1189.Dense.Ka
