import Erdos1189.Dichotomy

/-! Forget the support immediately. Only the number of used rows, the
union of hits and the price are retained in a scalar covering test. -/
namespace Erdos1189.Grid.Scalar
open Finset
variable {W H U A : Mask} {c : Price} {k e : ℕ}

abbrev Summary := ℕ × Mask × ℕ
def forget (s : State) : Summary := (s.1.card,s.2)
def add (W : Mask) (c : Price) (d b : ℕ) (s : Summary) : Summary :=
  (s.1+1, ink W d b ∪ s.2.1, c d b + s.2.2)
def within (k e : ℕ) (s : Summary) := s.1 ≤ k ∧ s.2.2 ≤ e
instance (k e s) : Decidable (within k e s) := by unfold within; infer_instance

def step (W : Mask) (c : Price) (k e : ℕ) : List ℕ → Finset Summary
  | [] => {(0,∅,0)}
  | d :: l =>
    let R := step W c k e l
    R ∪ R.biUnion (fun s => (((range d).image (fun b => add W c d b s)).filter (within k e)))

def dp (W U : Mask) (c : Price) (k e : ℕ) :=
  step W c k e (U.sort (· ≤ ·))

theorem forget_add {d b : ℕ} {s : State} (n : d ∉ s.1) :
    forget (put W c d b s) = add W c d b (forget s) := by
  simp only [forget,put,add,card_insert_of_notMem n]

theorem step_eq {l : List ℕ} (h : l.Nodup) :
    step W c k e l = (rows W full c k e l).image forget := by
  induction l with
  | nil => simp [step,rows,forget]
  | cons d l ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp h
    have nd {s : State} (m : s ∈ rows W full c k e l) : d ∉ s.1 :=
      fun z => n (List.mem_toFinset.mp (((mem_rows _ _ _ _ _ _ t _).mp m).2.1 z))
    simp only [step,rows,ih t,image_union]
    congr 1
    ext z
    simp only [mem_biUnion,mem_filter,mem_image,full]
    constructor
    · rintro ⟨_,⟨s,m,rfl⟩,⟨b,w,rfl⟩,q⟩
      rw [←forget_add (nd m)] at q ⊢
      exact ⟨_,⟨s,m,⟨b,w,rfl⟩,q⟩,rfl⟩
    · rintro ⟨_,⟨s,m,⟨b,w,rfl⟩,q⟩,rfl⟩
      refine ⟨_,⟨s,m,rfl⟩,⟨b,w,(forget_add (nd m)).symm⟩,q⟩

theorem dp_eq : dp W U c k e = (table W U full c k e).image forget :=
  step_eq (sort_nodup _ _)

theorem dp_card : (dp W U c k e).card ≤ (table W U full c k e).card :=
  by rw [dp_eq]; exact card_image_le

def filled (H U : Mask) (c : Price) (k e : ℕ) :=
  ∃ s ∈ dp H U c k e, H ⊆ s.2.1
instance (H U c k e) : Decidable (filled H U c k e) := by unfold filled; infer_instance

theorem filled_iff :
    filled H U c k e ↔ (finish H (table H U full c k e)).Nonempty := by
  simp only [filled,dp_eq,finish,Finset.Nonempty,mem_image,mem_filter]
  constructor
  · rintro ⟨_,⟨s,m,rfl⟩,q⟩
    exact ⟨_,s,⟨m,q⟩,rfl⟩
  · rintro ⟨_,s,⟨m,q⟩,rfl⟩
    exact ⟨_,⟨s,m,rfl⟩,q⟩

def localTest (H U : Mask) (k : ℕ) := filled H U zero k 0
instance (H U k) : Decidable (localTest H U k) := by unfold localTest; infer_instance

theorem local_iff : localTest H U k ↔ ∃ A ⊆ U, A.card ≤ k ∧ Possible H A := by
  rw [localTest,filled_iff]
  change (localBills H U k).Nonempty ↔ _
  simp only [Finset.Nonempty,mem_local]

end Erdos1189.Grid.Scalar
