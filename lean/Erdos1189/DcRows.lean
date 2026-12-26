import Erdos1189.DcData
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Splitting arbitrary partially assigned multisets, with independent marks per copy. -/
namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

abbrev Ink := Multiset Word

def paint (S : Scope) (L : Ink) : Loaded := L.map (Prod.mk S)
def FitsIn (W : Stock) (R : Loaded) := R.map Prod.fst ≤ W
def Full (W : Stock) (R : Loaded) := W ≤ R.map Prod.fst
def EmptyAt (S : Scope) (L : Ink) (x : Word) := ∀ y ∈ L, ¬Match S x y
def Avoids (R : Loaded) (x : Word) := ¬ Hit R x

variable {α β : Type} {s : Finset α} {A B W : Stock} {R T : Loaded}
    {L : Ink} {S : Scope} {x y : Word} {d : ℕ}

theorem split_add (h : FitsIn (A + B) R) :
    ∃ U V : Loaded, U + V = R ∧ FitsIn A U ∧ FitsIn B V := by
  unfold FitsIn at *
  induction R using Multiset.induction_on generalizing A B with
  | empty => exact ⟨0,0,rfl,by simp,by simp⟩
  | @cons a R ih =>
    rw [Multiset.map_cons] at h
    have m := Multiset.mem_of_le h (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_add.mp m with ma|mb
    · have e := Multiset.cons_erase ma
      rw [← e, Multiset.cons_add] at h
      obtain ⟨U,V,rfl,u,v⟩ := ih ((Multiset.cons_le_cons_iff _).mp h)
      refine ⟨a ::ₘ U,V,by simp,?_,v⟩
      rw [Multiset.map_cons, ← e]
      exact Multiset.cons_le_cons _ u
    · have e := Multiset.cons_erase mb
      rw [← e, Multiset.add_cons] at h
      obtain ⟨U,V,rfl,u,v⟩ := ih ((Multiset.cons_le_cons_iff _).mp h)
      refine ⟨U,a ::ₘ V,by simp,u,?_⟩
      rw [Multiset.map_cons, ← e]
      exact Multiset.cons_le_cons _ v

theorem split_sum {W : α → Stock} (h : FitsIn (∑ i ∈ s, W i) R) :
    ∃ U : α → Loaded, (∑ i ∈ s, U i) = R ∧ ∀ i ∈ s, FitsIn (W i) (U i) := by
  induction s using Finset.induction_on generalizing R with
  | empty =>
    have : R = 0 := by simpa [FitsIn] using h
    exact ⟨fun _ => 0, by simp [this], by simp⟩
  | @insert a s an ih =>
    rw [sum_insert an] at h
    obtain ⟨R,T,rfl,hR,hT⟩ := split_add h
    obtain ⟨U,rfl,hu⟩ := ih hT
    refine ⟨fun i => if i = a then R else U i,?_,?_⟩
    · rw [sum_insert an, ite_eq_left rfl]
      exact congrArg (R + ·) (sum_congr rfl fun i hi => ite_eq_right (by aesop))
    · intro i hi
      rcases mem_insert.mp hi with rfl|m
      · simpa using hR
      simp only [ite_eq_right (show i ≠ a by aesop)]
      exact hu i m

@[simp] theorem paint_map (S : Scope) (L : Ink) :
    (paint S L).map Prod.fst = block S L.card := by
  simp [paint,block,Multiset.map_map]

theorem split_block (h : FitsIn (block S d) R) :
    ∃ L : Ink, paint S L = R ∧ L.card ≤ d := by
  refine ⟨R.map Prod.snd,?_,?_⟩
  · rw [paint, Multiset.map_map]
    refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id _)
    rintro ⟨T,y⟩ hr
    have e : T ∈ block S d :=
      Multiset.mem_of_le h (Multiset.mem_map.mpr ⟨(T,y),hr,rfl⟩)
    have : T = S := (Multiset.mem_replicate.mp e).2
    simp [this]
  · have := Multiset.card_le_card h
    simpa [block] using this

theorem full_block (e : L.card = d) : Full (block S d) (paint S L) := by
  simp [Full,e]

theorem fit_block (e : L.card ≤ d) : FitsIn (block S d) (paint S L) := by
  simpa only [FitsIn,paint_map,block,Multiset.replicate_le_replicate] using e

theorem full_add (h : Full A R) (k : Full B T) : Full (A+B) (R+T) := by
  unfold Full at *
  rw [Multiset.map_add]
  exact add_le_add h k

theorem fit_add (h : FitsIn A R) (k : FitsIn B T) : FitsIn (A+B) (R+T) := by
  unfold FitsIn at *
  rw [Multiset.map_add]
  exact add_le_add h k

theorem full_sum {W : α → Stock} {U : α → Loaded}
    (h : ∀ i ∈ s, Full (W i) (U i)) : Full (∑ i ∈ s, W i) (∑ i ∈ s, U i) := by
  induction s using Finset.induction_on with
  | empty => simp [Full]
  | insert a s hs ih =>
    rw [sum_insert hs, sum_insert hs]
    exact full_add (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem fit_sum {W : α → Stock} {U : α → Loaded}
    (h : ∀ i ∈ s, FitsIn (W i) (U i)) : FitsIn (∑ i ∈ s, W i) (∑ i ∈ s, U i) := by
  induction s using Finset.induction_on with
  | empty => simp [FitsIn]
  | insert a s hs ih =>
    rw [sum_insert hs, sum_insert hs]
    exact fit_add (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

@[simp] theorem avoid_add : Avoids (R+T) x ↔ Avoids R x ∧ Avoids T x := by
  simp only [Avoids, Hit, Multiset.mem_add, not_exists, not_and, or_imp]
  aesop

@[simp] theorem avoid_sum {U : α → Loaded} :
    Avoids (∑ i ∈ s, U i) x ↔ ∀ i ∈ s, Avoids (U i) x := by
  induction s using Finset.induction_on with
  | empty => simp [Avoids,Hit]
  | insert a s ha ih => simp [sum_insert ha,ih]

@[simp] theorem avoid_paint : Avoids (paint S L) x ↔ EmptyAt S L x := by
  simp [Avoids,Hit,paint,EmptyAt]

theorem match_mono {T : Scope} (h : S ⊆ T) (m : Match T x y) : Match S x y :=
  fun p hp => m p (h hp)

theorem match_refl (S : Scope) (x : Word) : Match S x x := fun _ _ => rfl

theorem match_symm (h : Match S x y) : Match S y x := fun p hp => (h p hp).symm

theorem match_trans {z : Word} (h : Match S x y) (k : Match S y z) : Match S x z :=
  fun p hp => (h p hp).trans (k p hp)

@[simp] theorem match_one {p : ℕ} : Match {p} x y ↔ x p = y p := by simp [Match]

@[simp] theorem match_pair {p q : ℕ} : Match {p,q} x y ↔ x p = y p ∧ x q = y q := by
  simp [Match]

end
end Erdos1189.Dense.Dc
