import Erdos1189.GlobalLift
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}
open Erdos1189.Register

/-! Equality of the depths achievable by the two certificate formats.
The vector produced by global separation can be used unchanged. -/

theorem build_at (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (a : Global.adequate k x r) (y : result k x A) :
    ∃ B, Global.test (FieldAt k) (stock k x) k r (Global.execute k x r (k+1)).1 =
      .ok B ∧ ∃ Q : Plain k, ∃ M : Decorated k,
        inspect u r x A (plainTable u r (Adaptive.weight B)) Q M := by
  obtain ⟨B,m,p⟩ := Global.print a
  obtain ⟨s,t,w,q,R,g,_⟩ := necessary h v d y
  have b : policy u.toFinset k (rule k x A) :=
    fun _ => obeys h v d (bounded k x A) g
  obtain ⟨Q,V,f⟩ := complete h v d b p
  have l := detects h v d f.2 s t.le y.2.2.1.1
  exact ⟨B,m,_,_,realization d v (List.mem_toFinset.mp (s y.2.1.1)) s t f l⟩

theorem same_depth (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup) :
    (∃ W Q : Plain k, ∃ M : Decorated k, inspect u r x A W Q M) ↔
      result k x A ∧ Global.adequate k x r := by
  constructor
  · rintro ⟨W,Q,M,c⟩
    obtain ⟨_,_,_,g,_⟩ := (inspect_iff _ _ _ _ _ _ _ d v).mp c
    exact ⟨accept _ _ _ _ _ _ _ h d v c,
      _,_,implies_record h v d (bounded k x A) g (Cross.full k x)⟩
  rintro ⟨t,a⟩
  obtain ⟨_,_,q,V,g⟩ := build_at h v d a t
  exact ⟨_,q,V,g⟩

theorem by_outputs (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (a : result k x A) :
    (∃ W Q : Plain k, ∃ M : Decorated k, inspect u r x A W Q M) ↔
    Global.positives (Global.execute k x r (k+1)) := by
  rw [same_depth h v d,and_iff_right a,Global.at_depth]

end
end Erdos1189.Tape
