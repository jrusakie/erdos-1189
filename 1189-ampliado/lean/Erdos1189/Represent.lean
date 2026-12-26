import Erdos1189.PickDigit
/-! Unordered sets of best representatives of all but one letter. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}
variable {d b h c k : ℕ} {a : I → J → ℕ} {i : I} {x : J → ℕ}

def Batch (D : J → Finset ℕ) (S : I → Finset J) (A : Finset I)
    (d s b c h : ℕ) (j : J) (R : Finset I) :=
  R ⊆ A ∧ R.card = (D j).card - 1 ∧ (∀ i ∈ R, j ∈ S i ∧ (S i).card ≤ d) ∧
  ∀ r, permitted S A h j r → (R.filter fun i => r < tier S A h d i).card < target s b c r

theorem batch_exists (p : Scales k d s b c h)
    (w : usable D S A a d s b c h j) :
    ∃ R, Batch D S A d s b c h j R := by
  let L := D j \ failList D S A a h d j 3
  have n : (D j).card - 1 ≤ L.card := by
    have e : failList D S A a h d j 3 ⊆ D j := filter_subset _ _
    have t : (failList D S A a h d j 3).card < 2 := w 3 ⟨by decide,by simp⟩
    rw [show L = _ from rfl,card_sdiff_of_subset e]
    omega
  obtain ⟨Q,t,r⟩ := exists_subset_card_eq n
  let H (z : ℕ) := (uses S A j).filter fun i => a i j = z
  have y (z : Q) : ∃ i ∈ A, j ∈ S i ∧ a i j = z.val ∧ tier S A h d i ≤ 3 ∧
      ∀ l ∈ A, j ∈ S l → a l j = z.val → tier S A h d i ≤ tier S A h d l := by
    obtain ⟨m,e⟩ := mem_sdiff.mp (t z.2)
    have g : ¬ ∀ i ∈ A, j ∈ S i → a i j = z.val → 3 < tier S A h d i :=
      fun q => e (mem_filter.mpr ⟨m,q⟩)
    push Not at g
    obtain ⟨l,u,b₀,z',q⟩ := g
    have o : l ∈ H z.val := mem_filter.mpr ⟨mem_filter.mpr ⟨u,b₀⟩,z'⟩
    obtain ⟨i,m',a'⟩ := exists_min_image (H z.val) (tier S A h d) ⟨l,o⟩
    obtain ⟨m',u'⟩ := mem_filter.mp m'
    obtain ⟨k',e'⟩ := mem_filter.mp m'
    exact ⟨i,k',e',u',(a' _ o).trans q,fun i v g w =>
      a' _ (mem_filter.mpr ⟨mem_filter.mpr ⟨v,g⟩,w⟩)⟩
  choose f z v u g q using y
  have inj : Function.Injective f := by
    intro x x' e
    exact Subtype.ext ((u x).symm.trans ((congrArg (fun i => a i j) e).trans (u x')))
  refine ⟨univ.image f,?_,?_,?_,?_⟩
  · intro i m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact z _
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,r]
  · intro i m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    refine ⟨v _,?_⟩
    have a₀ := p.1
    have z₀ := g x
    unfold tier at z₀
    split_ifs at z₀ <;> omega
  · intro l m
    apply lt_of_le_of_lt _ (w _ m)
    refine card_le_card_of_injOn (fun i => a i j) ?_ ?_
    · intro i e
      obtain ⟨h',b'⟩ := mem_filter.mp e
      obtain ⟨x,_,rfl⟩ := mem_image.mp h'
      change a (f x) j ∈ failList D S A a h d j l
      rw [u x]
      exact mem_filter.mpr ⟨(mem_sdiff.mp (t x.2)).1,fun i y k h => b'.trans_le (q x _ y k h)⟩
    · intro i e i' e' eq
      obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp e).1
      obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp e').1
      exact congrArg f (Subtype.ext ((u x).symm.trans (eq.trans (u y))))


def live (S : I → Finset J) (V : Finset J) (i : I) := V ∩ S i

theorem next_stage [Fintype J] (w : Core D S U A) (q : Active S A U)
    (v : ∀ i, (D i).Nonempty) (p : Scales k d s b c h) (e : A.card ≤ k)
    {E : Finset I} (r : Stage D S U A T E) (t : ¬U ⊆ T) :
    ∃ j ∈ U \ T, ∃ B ⊆ A, ∃ R, Batch D (live S (U \ T)) B d s b c h j R ∧
        Stage D S U A (insert j T) ((E ∪ R) ∪ inside S A U (insert j T)) := by
  obtain ⟨a,g⟩ := w.1
  obtain ⟨B,m,f,l,y⟩ := continuation w q g v r t
  have z : ∀ i ∈ B, (live S (U \ T) i).Nonempty ∧ live S (U \ T) i ⊆ U \ T := by
    intro i u
    obtain ⟨j,a,b⟩ := l i u
    exact ⟨⟨j,mem_inter.mpr ⟨a,b⟩⟩,inter_subset_left⟩
  have c₀ : Full D (live S (U \ T)) (U \ T) B a := by
    refine ⟨fun i n j k b => f.1 i n j k (mem_inter.mp b).2,fun x k => ?_⟩
    obtain ⟨i,n,g⟩ := f.2 x k
    exact ⟨i,n,fun j t e => g _ t (mem_inter.mp e).2⟩
  obtain ⟨j,k,o⟩ := pick_digit v p ((card_le_card m).trans e) z c₀
  obtain ⟨R,x⟩ := batch_exists p o
  exact ⟨j,k,B,m,R,x,y j k R x.1 x.2.1 (fun i r => (mem_inter.mp (x.2.2.1 i r).1).2)⟩

end
end Erdos1189.Incidence
