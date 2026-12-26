import Erdos1189.SearchWidth
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! Sparse storage. Changes use only the keys introduced as local pivots. -/

variable {B : Raw R} {F : List (Raw R × R)}

def weight (B : Raw R) (b : Index) := amount b B
def active (B : Raw R) := (B.map Prod.fst).dedup

theorem finite (B : Raw R) : Search.listsAll (active B) (weight B) := by
  refine ⟨List.nodup_dedup _, fun b h => List.mem_dedup.mpr ?_⟩
  exact Classical.byContradiction (fun g => h (absent_amount g))

variable [DecidableEq R]

def store (B : Raw R) (S : Mask) (F : List (Raw R × R)) : Raw R :=
  let f := amend (weight B) S (weights F)
  let a := (active B ++ F.map (fun q => indexOf q.1)).dedup
  (a.filter fun b => decide (f b ≠ 0)).map fun b => (b,f b)

theorem unpack (B : Raw R) (S : Mask) (F : List (Raw R × R)) :
    weight (store B S F) = amend (weight B) S (weights F) := by
  ext b
  simp only [store,weight,read_pack _ (List.Nodup.filter _ (List.nodup_dedup _)),
    List.mem_filter,List.mem_dedup,List.mem_append,decide_eq_true_eq]
  split
  · rfl
  next t =>
    by_contra g
    apply t
    refine ⟨?_,Ne.symm g⟩
    by_contra! p
    have q : amount b B = 0 := absent_amount (fun j => p.1 (List.mem_dedup.mpr j))
    have z : weights F b = 0 := inactive (fun j => p.2 (List.mem_toFinset.mp j))
    exact g (by simp [amend,weight,q,z])

def test (U : Mask) (k r : ℕ) (B : Raw R) :=
  Search.query ∅ U k r (active B) (weight B) true

def cleared (U : Mask) (k r : ℕ) (B : Raw R) :=
  ∀ e ∈ ledger U k r, e.support = U → amountDue r (weight B) e = target R e

theorem reset (t : test U k r B = none) : cleared U k r B := by
  intro e h q
  exact Classical.byContradiction fun z => Search.safe (finite B) t _
    ⟨h,fun _ => q,by simp [unblocked],z⟩

theorem issued (t : test U k r B = some e) :
    e ∈ ledger U k r ∧ e.support = U ∧ amountDue r (weight B) e ≠ target R e := by
  obtain ⟨m,h,_,q⟩ := (Search.found (finite B) t).1
  exact ⟨m,h rfl,q⟩

end Erdos1189.Adaptive
