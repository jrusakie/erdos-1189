import Erdos1189.KcTest

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

variable {s : ℕ} {b n p g : Word} {F G : ℕ → Links} {V R : Scope} {T : Links}

def line (S : Scope) (j : ℕ) : Links := S.image fun i => (i,j)

@[simp] theorem mem_line {S : Scope} {i j k : ℕ} : (i,j) ∈ line S k ↔ i ∈ S ∧ j = k := by
  simp [line,eq_comm]

@[simp] theorem card_line (S : Scope) (j : ℕ) : (line S j).card = S.card :=
  card_image_of_injOn fun _ _ _ _ eq => congrArg Prod.fst eq

def bars (F : ℕ → Links) (n : Word) (i : ℕ) : Scope :=
  ((F i).image Prod.fst).filter fun z => (z,n i) ∈ F i

@[simp] theorem mem_bars {i z : ℕ} : z ∈ bars F n i ↔ (z,n i) ∈ F i := by
  exact ⟨fun h => (mem_filter.mp h).2,
         fun h => mem_filter.mpr ⟨mem_image.mpr ⟨(z,n i),h,rfl⟩,h⟩⟩

theorem included_bar (F : ℕ → Links) (n : Word) (i : ℕ) :
    line (bars F n i) (n i) ⊆ F i := by
  rintro ⟨z,k⟩ m
  obtain ⟨h,rfl⟩ := mem_line.mp m
  exact mem_bars.mp h

theorem disjoint_fibers {I : Scope} {f : ℕ → Links}
    (eq : (I.biUnion f).card = ∑ i ∈ I, (f i).card) {i j : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) : Disjoint (f i) (f j) := by
  have bound : ((I.erase i).biUnion f).card ≤ ∑ j ∈ I.erase i, (f j).card :=
    card_biUnion_le
  have e := card_union_add_card_inter (f i) ((I.erase i).biUnion f)
  rw [← biUnion_insert,insert_erase hi,eq,← add_sum_erase _ _ hi] at e
  have zero : (f i ∩ (I.erase i).biUnion f).card = 0 := by omega
  rw [card_eq_zero] at zero
  refine disjoint_left.mpr fun x hx hy => ?_
  have mem := mem_inter.mpr ⟨hx,mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩,hy⟩⟩
  exact notMem_empty x (zero ▸ mem)

structure Sharp (s : ℕ) (F : ℕ → Links) (V R : Scope) (T : Links)
    (n g : Word) : Prop where
  vs : V.card = s
  rs : R.card = s
  ts : T.card = s
  fc : ∀ i ∈ range s, (bars F n i).card = s-1
  proj : ∀ i ∈ range s, F i = line (bars F n i) (n i)
  sub : ∀ i ∈ range s, bars F n i ⊆ V
  lands : ∀ i ∈ range s, g i ∈ R
  inj : Set.InjOn g (range s)

theorem Probe.sharp (h : Probe s b F G V R T)
    (neg : Negative s b G n) (w : Witness s b F G p g) :
    Sharp s F V R T n g := by
  let f := fun i => line (bars F n i) (g i)
  let A := (range s).biUnion f
  have sub : V ×ˢ R ⊆ T ∪ A := by
    rintro ⟨z,x⟩ hx
    obtain ⟨hz,hr⟩ := mem_product.mp hx
    let u : Word := fun i => if (z,n i) ∈ F i then p i else n i
    have ok (i : ℕ) (hi : i ∈ range s) : u i < b i ∧ (z,u i) ∉ F i := by
      unfold u
      split
      · exact ⟨(w i hi).1,(w i hi).2.1 z⟩
      exact ⟨(neg i hi).1,by assumption⟩
    rcases h.cover z hz u ok x hr with test|⟨i,hi,link⟩
    · exact mem_union_left _ test
    refine mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_line.mpr ?_⟩)
    by_cases bad : (z,n i) ∈ F i
    · rw [show u i = p i from ite_eq_left bad] at link
      exact ⟨mem_bars.mpr bad,(w i hi).2.2 x link⟩
    rw [show u i = n i from ite_eq_right bad] at link
    exact False.elim ((neg i hi).2 x link)
  have lim (i : ℕ) (hi : i ∈ range s) : (f i).card ≤ s-1 := by
    have x := (card_le_card (included_bar F n i)).trans (h.fcost i hi)
    simpa only [f,card_line] using x
  have low := Nat.mul_le_mul h.vsize h.rsize
  have bound := card_le_card sub
  rw [card_product] at bound
  have both := card_union_le T A
  have ub : A.card ≤ ∑ i ∈ range s, (f i).card := card_biUnion_le
  have sb := sum_le_sum lim
  rw [sum_const,card_range,smul_eq_mul] at sb
  have t := h.tcost
  have a := h.many
  have div : s*s = s + s*(s-1) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    have := Nat.mul_le_mul_left s (show 1 ≤ s by omega)
    rw [Nat.mul_one] at this
    omega
  have vs : V.card = s := by
    have := h.vsize
    by_contra ne
    have q := Nat.mul_lt_mul_of_pos_right (show s < V.card by omega) (show 0 < s by omega)
    have := Nat.mul_le_mul_left V.card h.rsize
    omega
  have rs : R.card = s := by
    have := h.rsize
    rw [vs] at bound
    by_contra ne
    have := Nat.mul_lt_mul_of_pos_left (show s < R.card by omega) (show 0 < s by omega)
    omega
  have eq : V ×ˢ R = T ∪ A := eq_of_subset_of_card_le sub (by rw [card_product]; omega)
  have exactB (i : ℕ) (hi : i ∈ range s) : (bars F n i).card = s-1 := by
    have sh : (∑ i ∈ range s, (f i).card) = ∑ _ ∈ range s, (s-1) := by
      rw [sum_const,card_range,smul_eq_mul]
      omega
    simpa only [f,card_line] using (sum_eq_sum_iff_of_le lim).mp sh i hi
  have m (i : ℕ) (hi : i ∈ range s) (z : ℕ) (hz : z ∈ bars F n i) :
      z ∈ V ∧ g i ∈ R := by
    suffices (z,g i) ∈ V ×ˢ R from mem_product.mp this
    rw [eq]
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_line.mpr ⟨hz,rfl⟩⟩)
  refine ⟨vs,rs,by omega,exactB,?_,fun i hi z hz => (m i hi z hz).1,?_,?_⟩
  · intro i hi
    exact (eq_of_subset_of_card_le (included_bar F n i)
      (by rw [card_line,exactB i hi]; exact h.fcost i hi)).symm
  · intro i hi
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (bars F n i).card by rw [exactB i hi]; omega)
    exact (m i hi z hz).2
  intro i hi j hj same
  by_contra ne
  have sep := disjoint_fibers (I:=range s) (f:=f) (show A.card = ∑ i ∈ range s, (f i).card by omega)
    hi hj ne
  have dis : Disjoint (bars F n i) (bars F n j) := by
    refine disjoint_left.mpr fun z zi zj => disjoint_left.mp sep
      (show (z,g i) ∈ f i from mem_line.mpr ⟨zi,rfl⟩) (mem_line.mpr ⟨zj,same⟩)
  have small := card_le_card (show bars F n i ∪ bars F n j ⊆ V from
    union_subset (fun z hz => (m i hi z hz).1) (fun z hz => (m j hj z hz).1))
  rw [card_union_of_disjoint dis,exactB i hi,exactB j hj] at small
  omega

end
end Erdos1189.Dense.Kc
