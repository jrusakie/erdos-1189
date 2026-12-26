import Erdos1189.ClearZone
/-! Stream the common exterior as well. A failed joint test can force
a new exterior move even when both local tests individually succeed. -/
namespace Erdos1189.Grid.Stream
open Finset Fusion
variable {A B P Q L R : Demand} {a b : Atom} {c : Price} {k x n K E i m : ℕ}
    {W H U V S D : Mask} {j : Cut} {f : Need}

theorem compare [∀ i H, Decidable (f i H)] (p : Down f) :
    feasible f W U c K E = true ↔
      ∃ s ∈ Scalar.dp W U c K E, f s.1 (W \ s.2.1) := by
  rw [feasible_choices p,Scalar.dp_eq]
  constructor
  · rintro ⟨S,h,v,r,u,e,l⟩
    rw [missing_eq] at l
    have m : record W c S r ∈ table W U full c K E := mem_table.mpr
      ⟨⟨v,e⟩,h,r,fun _ z => mem_range.mpr (u _ z),rfl⟩
    exact ⟨_,mem_image_of_mem _ m,l⟩
  · rintro ⟨y,h,t⟩
    obtain ⟨s,m,rfl⟩ := mem_image.mp h
    obtain ⟨⟨v,e⟩,q,r,a,l⟩ := mem_table.mp m
    refine ⟨s.1,q,v,r,fun _ z => mem_range.mp (a _ z),?_,?_⟩
    · rw [l] at e
      exact e
    · rw [missing_eq]
      rw [l] at t
      exact t

theorem zone_id (W H : Mask) (j : Cut) (v : Bool) :
    rest (W \ H) ∅ j v = rest W H j v := by
  ext z
  simp [rest,and_assoc]

theorem outside_iff :
    feasible (joinTest U k K j) W (outside U j) zero K 0 = true ↔ Scalar.paired W U k K j := by
  rw [compare (down_join U k K j)]
  simp only [joinTest,zone_id,team_eq,Scalar.paired]

def combine (W U : Mask) (k i : ℕ) (J : Finset Cut) :=
  (∃ D ∈ J.powerset, feasible emptyOnly W U (charge J D) k (J.card*(i-1)) = true) ∨
    (∃ j ∈ J, feasible (joinTest U k (k-i) j) W (outside U j) zero (k-i) 0 = true)
instance (W U k i J) : Decidable (combine W U k i J) := by
  unfold combine
  infer_instance

theorem combine_eq {J : Finset Cut} :
    combine W U k i J = Scalar.feasible W U k i J := by
  simp only [combine,empty_iff,outside_iff,Scalar.feasible]

theorem combine_iff {J : Finset Cut} :
    combine W U k i J ↔ ∃ S ⊆ U, S.card ≤ k ∧ Possible W S := by
  rw [combine_eq,Scalar.feasible_iff]

def limits (k : ℕ) (D : Mask) :=
  (range (k+1)).filter fun i => combine (range (period D)) D i (threshold k) (cuts (width k))

theorem limits_eq : limits k D = Scalar.sizes k D := by
  ext i
  simp only [limits,Scalar.sizes,mem_filter]
  exact and_congr_right fun _ => Iff.of_eq combine_eq

def select (k : ℕ) (D : Mask) (h : (limits k D).Nonempty) :=
  let n := (limits k D).min' h
  Scalar.one (fun U => combine (range (period D)) U n (threshold k) (cuts (width k))) D

theorem select_eq (h : (limits k D).Nonempty) (t : (Scalar.sizes k D).Nonempty) :
    select k D h = Scalar.smallest k D t := by
  have e : (limits k D).min' h = (Scalar.sizes k D).min' t := by simp only [limits_eq]
  unfold select Scalar.smallest
  dsimp only
  rw [e]
  exact one_same (fun _ => combine_eq) _

def winner (k : ℕ) (D : Mask) : Collection :=
  if h : (limits k D).Nonempty then {select k D h} else ∅

theorem winner_eq (k : ℕ) (D : Mask) : winner k D = Transport.batch k D := by
  rw [winner,Transport.batch,Scalar.takeOne]
  split <;> split
  · rw [select_eq _ ‹(Scalar.sizes k D).Nonempty›]
  · rename_i h t
    exact (t (by rwa [←limits_eq])).elim
  · rename_i h t
    exact (h (by rwa [limits_eq])).elim
  · rfl

end Erdos1189.Grid.Stream
