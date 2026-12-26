import Erdos1189.RotationLine
namespace Erdos1189.Rotation
open Finset Erdos1189.Register Erdos1189.Grid
open Erdos1189.Orbit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A : Finset ℕ} {a z g : ℕ → ℕ}
    {F : Machine K ℕ → Machine K ℕ} {M N : Machine K ℕ}

/-! Universal products on a single active letter. Once a site is
forgotten one may set its active letter to 1. Its absence is retained. -/

def single (i j : ℕ) := if j = i then 1 else 0

def reset (i j t : ℕ) := if j = i ∧ t ≠ 0 then 1 else t

def allAt (F : Machine K ℕ → Machine K ℕ) (M : Machine K ℕ) (i : ℕ) :=
  reletter (double F M (single i) (levels i)) (reset i)

theorem at_one (p : a i = 0) : evalAt (reletter M (reset i)) u S a = evalAt M u S a := by
  rw [evalAt,reletter_score,evalAt]
  congr 1
  funext j
  by_cases q : j = i
  · subst j
    by_cases h : i ∈ S <;> simp [encode,reset,p,h]
  simp [reset,q]

theorem same_letter (i n : ℕ) (a : ℕ → ℕ) :
    evalAt M u S (addTo (single i) a n) = evalAt M u S (vary i a (n%i)) := by
  rw [evalAt,evalAt]
  congr 1
  funext j
  by_cases q : j = i
  · subst j
    simp [single,vary,encode,addTo,Nat.add_mod_mod]
  simp [single,vary,encode,addTo,q]

theorem quantified (t : 0 < i) (P : ℕ → Prop) :
    (∀ n < 2 ^ levels i, ¬ P (n%i)) ↔ ¬ ∃ m ∈ range i, P m := by
  constructor
  · rintro l ⟨m,e,f⟩
    have q := mem_range.mp e
    exact l m (q.trans_le (covers_power i)) (by rwa [Nat.mod_eq_of_lt q])
  exact fun q n _ b => q ⟨_,mem_range.mpr (Nat.mod_lt n t),b⟩

theorem single_site (f : faithful u k F) (s : S ⊆ u.toFinset) (b : S.card ≤ k)
    (t : 0 < i) (y : a i = 0) (P : ℕ → Prop)
    (q : ∀ h, evalAt M u S (vary i a h) = showBit K (¬ P h)) :
    evalAt (allAt F M i) u S a = showBit K (¬ ∃ m ∈ range i, P m) := by
  rw [allAt,at_one y]
  have e (h : ℕ) : evalAt M u S (addTo (single i) a h) = showBit K (¬ P (h%i)) := by
    rw [same_letter,q]
  rw [doubled f s b _ e,quantified t P]

end
end Erdos1189.Rotation
