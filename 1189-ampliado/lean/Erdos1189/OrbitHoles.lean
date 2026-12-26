import Erdos1189.OrbitSeed
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Universal quantification over the integer line is performed
BEFORE existential elimination of any mark. -/

def failed (L : ℕ) (S : Mask) : List ℕ → (ℕ → ℕ) → Prop
  | [],a => ¬success S a
  | i::w,a => ∃ t ∈ range i, failed L S w (move a ((L/i)*t))

def covers (S : Mask) (a : ℕ → ℕ) := ∀ n : ℕ, success S (move a n)

def completeLine (u : List ℕ) := complement (spread (period u.toFinset) seed u)

theorem failed_value (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup)
    (v : legal u) (s : S ⊆ u.toFinset) (f : w.toFinset ⊆ u.toFinset) (a : ℕ → ℕ) :
    view u ξ (spread (period u.toFinset) seed w) S a =
    flag (failed (period u.toFinset) S w a) := by
  induction w generalizing a with
  | nil => exact seed_value η d v s _
  | cons i w ih =>
    rw [List.toFinset_cons,insert_subset_iff] at f
    rw [spread,failed]
    exact disjunction η d v _ _ (gather_move η d v f.1 _ _ _) (fun _ _ => ih f.2 _)

theorem initial (a : ℕ → ℕ) : move a 0 = a := funext fun _ => Nat.add_zero _

theorem repeat_move (a : ℕ → ℕ) (n m : ℕ) : move (move a n) m = move a (n+m) :=
  funext fun _ => Nat.add_assoc ..

theorem at_origin (v : legal u) (h : ¬success S a) (L : ℕ) :
    failed L S u a := by
  induction u with
  | nil => exact h
  | cons i u ih =>
    have p := size v List.mem_cons_self
    have q : legal u := fun j m => v j (List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ (List.mem_toFinset.mp m)))
    rw [failed]
    exact ⟨0,mem_range.mpr p,by simpa [initial] using ih q⟩

theorem persistent (w : List ℕ) (L : ℕ) (p : covers S a) : ¬failed L S w a := by
  induction w generalizing a with
  | nil =>
    rw [failed,not_not]
    simpa [initial] using p 0
  | cons i w ih =>
    rw [failed]
    rintro ⟨t,_,e⟩
    refine ih ?_ e
    intro n
    simpa only [repeat_move] using p ((L/i)*t+n)

theorem failed_iff (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup)
    (v : legal u) (s : S ⊆ u.toFinset) :
    ¬failed (period u.toFinset) S u a ↔ covers S a := by
  refine ⟨fun h n => ?_,persistent _ _⟩
  by_contra q
  have t := invariant η d v seed S a n
  rw [failed_value η d v s Subset.rfl,failed_value η d v s Subset.rfl,flag_inj] at t
  exact h (t.mp (at_origin v q _))

theorem all_points (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup)
    (v : legal u) (s : S ⊆ u.toFinset) (a : ℕ → ℕ) :
    view u ξ (completeLine u) S a = flag (covers S a) := by
  rw [completeLine,negate d v,failed_value η d v s Subset.rfl,flag_not,flag_inj,
    failed_iff η d v s]

end
end Erdos1189.Orbit
