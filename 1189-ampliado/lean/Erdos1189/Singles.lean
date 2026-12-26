import Erdos1189.Beacon
/-! Large alphabets must have single-coordinate selections, forcing
their lower digits to have appeared. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Incidence
open Real
variable {N k n m i j r s B C h p : ℕ} {a b d : ℝ} {A H : Finset ℕ}
    {L : List (Place N)} {P Q Y : ℕ → Finset ℕ}
local instance (priority := high) (N : ℕ) : DecidableEq (Place N) := Classical.typeDecidableEq _

theorem except_iff {I J : Type} {S : I → Finset J} {U : Finset J} {L : List J}
    {P Y : ℕ → Finset I} {x : I} :
    x ∈ exceptions S U L P Y i ↔ x ∈ Y i ∧ x ∉ single S U L P i := mem_sdiff

theorem single_iff :
    m ∈ single (support N) univ L P i ↔ m ∈ P i ∧ (after L i m).card = 1 := mem_filter

def missed (L : List (Place N)) (P Y : ℕ → Finset ℕ) (i : ℕ) :=
  exceptions (support N) univ L P Y i

theorem missed_sub (L : List (Place N)) (P Y : ℕ → Finset ℕ) (i : ℕ) :
    missed L P Y i ⊆ Y i := fun _ h => (except_iff.mp h).1

theorem missed_mem : m ∈ missed L P Y i ↔ m ∈ Y i ∧ m ∉ single (support N) univ L P i :=
  except_iff

variable (R : Reading k r B C h A L P Q Y)
include R

theorem Reading.unary (v : i < L.length)
    (u : m ∈ single (support N) univ L P i) : after L i m = {L[i]} := by
  obtain ⟨p,t⟩ := single_iff.mp u
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr ((R.batch v).2.2.1 m p).1)
    (by simpa using t.le) |>.symm

theorem Reading.missed_lt (v : i < L.length) :
    (missed L P P i).card < C := by
  have t := (R.batch v).2.2.2 0 ⟨by decide,by simp⟩
  refine lt_of_le_of_lt (card_le_card ?_) (show _ < C from t)
  intro x u
  obtain ⟨g,f⟩ := missed_mem.mp u
  have o : 0 < (after L i x).card := card_pos.mpr ⟨_,((R.batch v).2.2.1 x g).1⟩
  have l : (after L i x).card ≠ 1 := fun q => f (single_iff.mpr ⟨g,q⟩)
  refine mem_filter.mpr ⟨g,?_⟩
  unfold tier
  split_ifs <;> omega

theorem Reading.has_unary (v : i < L.length) (e : C < columns L i) :
    (single (support N) univ L P i).Nonempty := by
  by_contra q
  have t : P i ⊆ missed L P P i := fun x u => missed_mem.mpr ⟨u,fun z => q ⟨x,z⟩⟩
  have w := (card_le_card t).trans_lt (R.missed_lt v)
  rw [R.slots v,fee,visits] at w
  omega


theorem Reading.order (v : i < L.length) (e : C < columns L i)
    (t : j < i) (x : columns L j = columns L i) : (L[j]'(t.trans v)).snd.val ≤ L[i].snd.val := by
  obtain ⟨m,u⟩ := R.has_unary (t.trans v) (e.trans_eq x.symm)
  have f := R.unary (t.trans v) u
  have g : L[j] ∈ after L j m := by rw [f]; exact mem_singleton_self _
  have s := mem_support.mp (after_mem.mp g).2
  rw [columns_at (t.trans v),columns_at v] at x
  change L[j].fst.val = L[i].fst.val at x
  have s := s.trans_eq (congrArg (fun p => m.factorization p) x)
  by_contra! h
  have y : L[i] ∈ after L j m :=
    after_mem.mpr ⟨fun z => new_column R.steps.1 v (seen_mono t.le z),
      mem_support.mpr (h.trans s)⟩
  rw [f,mem_singleton] at y
  exact t.ne (R.steps.1.getElem_inj_iff.mp y.symm)

theorem Reading.plain_slot (v : i < L.length) (e : C < columns L i)
    (u : m ∈ single (support N) univ L P i) : m ∈ plain k (columns L) i := by
  have g := R.unary v u
  have l : L[i] ∈ after L i m := by rw [g]; exact mem_singleton_self _
  have s := mem_support.mp (after_mem.mp l).2
  have p := R.read v.le (R.picked v (single_iff.mp u).1)
  rw [g,prod_singleton,←columns_at v] at p
  have t : ∀ j < i, columns L j = columns L i → j ∈ before L i m := by
    intro j w z
    have q := R.order v e w z
    rw [columns_at (w.trans v),columns_at v] at z
    change L[j].fst.val = L[i].fst.val at z
    refine (before_mem v.le).mpr ⟨w,mem_support.mpr ?_⟩
    exact (lt_of_le_of_lt q s).trans_eq (congrArg (fun p => m.factorization p) z.symm)
  have b := R.route.plain_mem v (before_sub _ _ m) t
  rwa [p] at b

end
end Erdos1189.Refined
