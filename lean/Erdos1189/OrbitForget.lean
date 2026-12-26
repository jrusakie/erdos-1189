import Erdos1189.OrbitPoints
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! A partially eliminated array keeps all information needed to
reconstruct a covering assignment from a positive value. -/

def forget (X : Device) : List ℕ → Device
  | [] => X
  | i::w => anyOf i (free i) (forget X w)

def extension (S U : Mask) (w : List ℕ) (a : ℕ → ℕ) :=
  ∃ z, covers S z ∧ (∀ i ∈ w, z i < i) ∧ (∀ i ∈ U, i ∉ w → z i = a i)

theorem no_extension (s : S ⊆ U) : extension S U [] a ↔ covers S a := by
  constructor
  · rintro ⟨z,b,_,g⟩
    exact (congruent_marks fun i m => g i (s m) (by simp)).mp b
  intro t
  exact ⟨a,t,by simp,fun _ _ _ => rfl⟩

theorem grow (m : i ∈ U) (t : i ∉ w) (g : a i = 0) :
    (∃ h ∈ range i, extension S U w (vary i a h)) ↔ extension S U (i::w) a := by
  constructor
  · rintro ⟨h,p,z,f,b,y⟩
    refine ⟨z,f,?_,?_⟩
    · intro j q
      rcases List.mem_cons.mp q with rfl|n
      · rw [y _ m t]
        simpa [vary,g] using mem_range.mp p
      exact b _ n
    intro j q n
    have e : j ≠ i := fun z => n (List.mem_cons.mpr (Or.inl z))
    rw [y _ q (fun h => n (List.mem_cons_of_mem _ h))]
    simp [vary,e]
  rintro ⟨z,f,b,y⟩
  refine ⟨z i,mem_range.mpr (b _ List.mem_cons_self),z,f,
    fun j n => b j (List.mem_cons_of_mem _ n),?_⟩
  intro j q n
  by_cases e : j = i
  · subst j; simp [vary,g]
  rw [y _ q (by simp [e,n])]
  simp [vary,e]

theorem forget_value (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup)
    (v : legal u) (s : S ⊆ u.toFinset) (f : w.toFinset ⊆ u.toFinset) (n : w.Nodup)
    (z : ∀ i ∈ w, a i = 0) :
    view u ξ (forget (completeLine u) w) S a = flag (extension S u.toFinset w a) := by
  induction w generalizing a with
  | nil => rw [forget,all_points η d v s,no_extension s]
  | cons i w ih =>
    rw [List.toFinset_cons,insert_subset_iff] at f
    obtain ⟨q,r⟩ := List.nodup_cons.mp n
    rw [forget,←grow f.1 q (z _ List.mem_cons_self)]
    apply disjunction η d v _ _ (gather_vary η d v f.1 _ _ _)
    intro t _
    refine ih f.2 r ?_
    intro j b
    have h := z j (List.mem_cons_of_mem _ b)
    have g : j ≠ i := fun e => q (e ▸ b)
    simp [vary,h,g]

theorem allowed (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup)
    (v : legal u) (s : S ⊆ u.toFinset) :
    view u ξ (forget (completeLine u) u) S (fun _ => 0) = flag (IsCoveringSet S) := by
  rw [forget_value η d v s Subset.rfl d (fun _ _ => rfl),flag_inj]
  constructor
  · rintro ⟨a,r,_⟩
    exact to_integers v s r
  intro p
  obtain ⟨a,q,t⟩ := from_integers v s p
  exact ⟨a,t,fun i m => q i (List.mem_toFinset.mpr m),
    fun _ m b => (b (List.mem_toFinset.mp m)).elim⟩

end
end Erdos1189.Orbit
