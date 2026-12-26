import Erdos1189.RotationSite
namespace Erdos1189.Rotation
open Finset Erdos1189.Register Erdos1189.Grid
open Erdos1189.Orbit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A : Finset ℕ} {a z g : ℕ → ℕ}
    {F : Machine K ℕ → Machine K ℕ} {M N : Machine K ℕ}

/-! Taking the complement between the two runs enforces the order
of quantifiers. During the second run the state means that no
extension by the discarded sites covers. -/

def negative (F : Machine K ℕ → Machine K ℕ) (u : List ℕ) :
    List ℕ → Machine K ℕ
  | [] => F (flip (placement F u))
  | i::w => allAt F (negative F u w) i

def positiveRows (F : Machine K ℕ → Machine K ℕ) (u : List ℕ) :=
  F (flip (negative F u u))

theorem excluded (f : faithful u k F) (v : legal u) (s : S ⊆ u.toFinset)
    (b : S.card ≤ k) (t : w.toFinset ⊆ u.toFinset) (n : w.Nodup)
    (q : ∀ i ∈ w, a i = 0) :
    evalAt (negative F u w) u S a = showBit K (¬ extension S u.toFinset w a) := by
  induction w generalizing a with
  | nil =>
    rw [negative,f _ _ _ s b,flipping,places f v s b,not_bit,no_extension s]
  | cons i w ih =>
    rw [List.toFinset_cons,insert_subset_iff] at t
    obtain ⟨y,e⟩ := List.nodup_cons.mp n
    have g := q _ List.mem_cons_self
    rw [negative,←grow t.1 y g]
    apply single_site f s b (Nat.zero_lt_one.trans (v _ t.1)) g
    intro h
    apply ih t.2 e
    intro j r
    have l : j ≠ i := fun m => y (m ▸ r)
    simp [vary,l,q _ (List.mem_cons_of_mem _ r)]

theorem full_extension (v : legal u) (s : S ⊆ u.toFinset) :
    extension S u.toFinset u (fun _ => 0) ↔ IsCoveringSet S := by
  constructor
  · rintro ⟨a,r,_⟩
    exact to_integers v s r
  intro t
  obtain ⟨a,q,t⟩ := from_integers v s t
  exact ⟨a,t,fun i m => q i (List.mem_toFinset.mpr m),
    fun _ m b => (b (List.mem_toFinset.mp m)).elim⟩

theorem coverable (f : faithful u k F) (d : u.Nodup) (v : legal u)
    (s : S ⊆ u.toFinset) (b : S.card ≤ k) :
    evalAt (positiveRows F u) u S (fun _ => 0) = showBit K (IsCoveringSet S) := by
  rw [positiveRows,f _ _ _ s b,flipping,excluded f v s b Subset.rfl d (fun _ _ => rfl),
    not_bit,not_not,full_extension v s]

end
end Erdos1189.Rotation
