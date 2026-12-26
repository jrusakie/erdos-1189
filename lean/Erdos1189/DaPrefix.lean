import Erdos1189.DcData
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

structure Layer (n D : ℕ) (V : Pattern) (F : ℕ → Scope) : Prop where
  scale : 2 ≤ n
  good : Good D V
  sub : ∀ i, F i ⊆ band n i
  haveLeaf : ∀ i ∈ V.biUnion id, (F i).Nonempty

variable {n D i j p : ℕ} {V : Pattern} {F : ℕ → Scope} {v w S T : Scope}

theorem mem_band : p ∈ band n i ↔ (n^i < p ∧ p ≤ n^(i+1)) ∧ p.Prime := by
  simp [band]

theorem in_bands (hv : v ∈ V) (hi : i ∈ v) : i ∈ V.biUnion id :=
  mem_biUnion.mpr ⟨v,hv,hi⟩

theorem Good.range {i : ℕ} (h : Good D V) (hi : i ∈ V.biUnion id) :
    100 ≤ i ∧ i+101 ≤ 300*D ∧ (i+101 ≤ 200*D ∨ 200*D+100 ≤ i) := by
  obtain ⟨v,hv,e⟩ := mem_biUnion.mp hi
  exact h.separated v hv i e

theorem Good.nonempty (h : Good D V) (hv : v ∈ V) : v.Nonempty :=
  card_pos.mp ((by decide : 0 < 2).trans_le (h.length _ hv))

theorem prefix_sub (h : S ∈ prefixes F v) : S ⊆ v.biUnion F :=
  mem_powerset.mp (mem_filter.mp h).1

theorem prefix_one (h : S ∈ prefixes F v) (hi : i ∈ v) :
    ∃ p, S ∩ F i = {p} := card_eq_one.mp ((mem_filter.mp h).2 i hi)

theorem prefix_take (h : S ∈ prefixes F v) (hi : i ∈ v) :
    ∃ p ∈ S, p ∈ F i := by
  obtain ⟨p,hp⟩ := prefix_one h hi
  exact ⟨p,mem_inter.mp (hp.symm ▸ mem_singleton_self p)⟩

theorem prefix_unique (h : S ∈ prefixes F v) (hi : i ∈ v) {a b : ℕ}
    (sa : a ∈ S) (fa : a ∈ F i) (sb : b ∈ S) (fb : b ∈ F i) : a = b := by
  obtain ⟨p,hp⟩ := prefix_one h hi
  have ha := mem_inter.mpr ⟨sa,fa⟩
  have hb := mem_inter.mpr ⟨sb,fb⟩
  rw [hp,mem_singleton] at ha hb
  exact ha.trans hb.symm

theorem prefix_select (h : S ∈ prefixes F v) :
    ∃ u : ℕ → ℕ, (∀ i ∈ v, u i ∈ F i) ∧ v.image u = S := by
  choose! u hu he using fun i hi => prefix_take h (i := i) hi
  refine ⟨u,he,Subset.antisymm (image_subset_iff.mpr hu) ?_⟩
  intro p hp
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp (prefix_sub h hp)
  exact mem_image.mpr ⟨i,hi,prefix_unique h hi (hu i hi) (he i hi) hp fi⟩

theorem prefix_card (h : S ∈ prefixes F v) : S.card ≤ v.card := by
  obtain ⟨u,_,rfl⟩ := prefix_select h
  exact card_image_le

namespace Layer
variable (h : Layer n D V F)
include h

theorem part (e : p ∈ F i) :
    (n^i < p ∧ p ≤ n^(i+1)) ∧ p.Prime := mem_band.mp (h.sub i e)

theorem index (e : p ∈ F i) (f : p ∈ F j) : i = j := by
  obtain ⟨a,b⟩ := (h.part e).1
  obtain ⟨c,d⟩ := (h.part f).1
  have n1 : 0 < n := by have := h.scale; omega
  by_contra ne
  rcases Ne.lt_or_gt ne with lt|lt
  · exact c.not_ge (b.trans (Nat.pow_le_pow_right n1 lt))
  · exact a.not_ge (d.trans (Nat.pow_le_pow_right n1 lt))

theorem assembly {u : ℕ → ℕ} (f : ∀ i ∈ v, u i ∈ F i) :
    v.image u ∈ prefixes F v := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (image_subset_iff.mpr fun i hi =>
    mem_biUnion.mpr ⟨i,hi,f i hi⟩), fun i hi => card_eq_one.mpr ⟨u i,?_⟩⟩
  ext a
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp x
    rw [h.index (f j hj) e]
  · rintro rfl
    exact ⟨mem_image_of_mem u hi,f i hi⟩

theorem inj {u : ℕ → ℕ} (f : ∀ i ∈ v, u i ∈ F i) :
    Set.InjOn u v := by
  intro i hi j hj e
  exact h.index (f i hi) (e.symm ▸ f j hj)

theorem extend (hv : v ∈ V) (hi : i ∈ v) (hp : p ∈ F i) :
    ∃ S ∈ prefixes F v, p ∈ S := by
  choose! u hu using fun j hj => h.haveLeaf j (in_bands hv hj)
  let a := fun j => if j = i then p else u j
  have ha (j) (hj : j ∈ v) : a j ∈ F j := by
    by_cases e : j = i
    · simpa [a,e] using hp
    · simpa [a,e] using hu j hj
  exact ⟨_,h.assembly ha,mem_image.mpr ⟨i,hi,by simp [a]⟩⟩

theorem anti (hv : v ∈ V) (hw : w ∈ V) (hs : S ∈ prefixes F v)
    (ht : T ∈ prefixes F w) (sub : T ⊆ S) : w = v ∧ T = S := by
  have e : w = v := by
    apply h.good.anti _ hw _ hv
    intro i hi
    obtain ⟨p,hp,hf⟩ := prefix_take ht hi
    obtain ⟨j,hj,hg⟩ := mem_biUnion.mp (prefix_sub hs (sub hp))
    exact (h.index hf hg).symm ▸ hj
  subst w
  refine ⟨rfl,Subset.antisymm sub ?_⟩
  intro p hp
  obtain ⟨i,hi,hf⟩ := mem_biUnion.mp (prefix_sub hs hp)
  obtain ⟨q,hq,hg⟩ := prefix_take ht hi
  rwa [prefix_unique hs hi hp hf (sub hq) hg]

end Layer

end
end Erdos1189.Dense
