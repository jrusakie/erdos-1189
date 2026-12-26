import Erdos1189.DcCycle

/-! Gluing the independent cycles and forcing the separating property. -/
namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

theorem prod_rigid {α : Type} {s : Finset α} {f g : α → ℕ}
    (pos : ∀ i ∈ s, 0 < f i) (lo : ∀ i ∈ s, f i ≤ g i)
    (hi : (∏ i ∈ s, g i) ≤ ∏ i ∈ s, f i) : ∀ i ∈ s, g i = f i := by
  intro i h
  by_contra e
  have ht := lt_of_le_of_ne (lo i h) (Ne.symm e)
  exact (not_lt_of_ge hi) (prod_lt_prod₀ pos lo ⟨i,h,ht⟩)

namespace Data
variable (t : Data)

def cycleIndex (p : ℕ) :=
  if h : ∃ i < t.l, p ∈ t.f i then h.choose else 0
def glue (z : ℕ → Word) (p : ℕ) := z (t.cycleIndex p) p

structure Signals (R : Loaded) (W : Finset Word) : Prop where
  many : 2^t.l ≤ W.card
  validOn : ∀ w ∈ W, ∀ p ∈ t.M, w p < p
  inject : ∀ w ∈ W, ∀ z ∈ W, Match t.M w z → w = z
  avoids : ∀ w ∈ W, ∀ x, Match t.M x w → Avoids R x
  exactSize : W.card ≤ 2^t.l → Full t.circuits R ∧
    ∀ w ∈ W, ∀ z ∈ W, ∀ S, Reads t.l t.f S → Match (S ∩ t.M) w z → w = z

variable {t} {i p : ℕ} {R : Loaded} {U : ℕ → Finset Word} {z z' : ℕ → Word}

theorem mem_M : p ∈ t.M ↔ ∃ i < t.l, p ∈ t.f i := by
  simp [M,markers]

theorem cycle_sub (hi : i < t.l) : t.f i ⊆ t.M :=
  fun _ hp => mem_M.mpr ⟨i,hi,hp⟩

theorem Sound.glue_eq (h : t.Sound) (hi : i < t.l) (hp : p ∈ t.f i) (z : ℕ → Word) :
    t.glue z p = z i p := by
  have a : ∃ j < t.l, p ∈ t.f j := ⟨i,hi,hp⟩
  have e : a.choose = i := by
    by_contra ne
    exact disjoint_left.mp (h.cycles.2 _ a.choose_spec.1 i hi ne) a.choose_spec.2 hp
  simp [glue,cycleIndex,a,e]

theorem Sound.glue_inj (h : t.Sound) {r : ℕ → Loaded}
    (hz : z ∈ box (range t.l) (fun i => survivors (t.f i) (r i)))
    (hz' : z' ∈ box (range t.l) (fun i => survivors (t.f i) (r i)))
    (m : Match t.M (t.glue z) (t.glue z')) : z = z' := by
  refine box_ext hz hz' ?_
  intro i hi
  refine box_ext (mem_survivors.mp (box_on hz i hi)).1
    (mem_survivors.mp (box_on hz' i hi)).1 ?_
  intro p hp
  have a := mem_range.mp hi
  rw [← h.glue_eq a hp z,← h.glue_eq a hp z']
  exact m p (cycle_sub a hp)

theorem Sound.signals (h : t.Sound) (hr : FitsIn t.circuits R) :
    ∃ W, t.Signals R W := by
  obtain ⟨r,rfl,pr⟩ := split_sum hr
  let U := fun i => survivors (t.f i) (r i)
  let Z := box (range t.l) U
  have len (i : ℕ) (hi : i ∈ range t.l) : 2 ≤ (t.f i).card :=
    le_trans (by decide : 2 ≤ 3) (h.cycles.1 i (mem_range.mp hi))
  have sz (i : ℕ) (hi : i ∈ range t.l) : ∀ p ∈ t.f i, 2 ≤ p :=
    fun p hp => h.marker_size p (cycle_sub (mem_range.mp hi) hp)
  have many (i : ℕ) (hi : i ∈ range t.l) : 2 ≤ (U i).card :=
    cycle_two (pr i hi) (len i hi) (sz i hi)
  have eq : (Z.image t.glue).card = ∏ i ∈ range t.l, (U i).card := by
    rw [card_image_of_injOn]
    · exact box_card _ _
    intro x hx y hy e
    exact h.glue_inj hx hy (e ▸ match_refl _ _)
  refine ⟨Z.image t.glue,?_,?_,?_,?_,?_⟩
  · rw [eq]
    simpa using prod_le_prod₀ (s:=range t.l) (f:=fun _ => 2) (fun _ _ => Nat.zero_le _) many
  · intro w hw p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨i,hi,pi⟩ := mem_M.mp hp
    rw [h.glue_eq hi pi]
    exact mem_range.mp (box_on (mem_survivors.mp (box_on hz i (mem_range.mpr hi))).1 p pi)
  · intro w hw z hz m
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact congrArg t.glue (h.glue_inj hu hv m)
  · intro w hw x m
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    refine avoid_sum.mpr fun i hi => (mem_survivors.mp (box_on hu i hi)).2 x ?_
    intro p hp
    exact (m _ (cycle_sub (mem_range.mp hi) hp)).trans (h.glue_eq (mem_range.mp hi) hp u)
  intro k
  rw [eq] at k
  have sat := prod_rigid (s:=range t.l) (f:=fun _ => 2) (g:=fun i => (U i).card)
    (fun _ _ => by decide) many (by simpa using k)
  have ci (i : ℕ) (hi : i ∈ range t.l) :=
    cycle_exact (pr i hi) (len i hi) (sz i hi) (sat i hi).le
  refine ⟨full_sum fun i hi => (ci i hi).1,?_⟩
  intro w hw z hz S read m
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  apply congrArg t.glue
  refine box_ext hu hv ?_
  intro i hi
  by_contra ne
  have thin := (ci i hi).2 _ (box_on hu i hi) _ (box_on hv i hi) ne
  have it := mem_range.mp hi
  refine thin.no_match inter_subset_right (read i it) ?_
  intro p hp
  obtain ⟨a,b⟩ := mem_inter.mp hp
  rw [←h.glue_eq it b u,←h.glue_eq it b v]
  exact m _ (mem_inter.mpr ⟨a,cycle_sub it b⟩)

end Data
end
end Erdos1189.Dense.Dc
