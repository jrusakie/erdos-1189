import Erdos1189.Reprice
namespace Erdos1189.Compression
open Erdos1189.Phase Finset Matrix Erdos1189.Register Erdos1189.Span Erdos1189.Tape Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]
variable {e c b z : Index} {P : Collection} {w : Quote k} {A S T C : Mask}

/-! Universal width bounds for the three programs at the same depth.
These are width bounds, not small bounds for dense transition tables. -/

def compact (u : List ℕ) (k x r : ℕ) (A : Mask) :=
  let b := budget k r u.length
  let L := period u.toFinset
  ∃ W Q : Plain k, ∃ R : Decorated k,
    width W ≤ b ∧ width Q ≤ (2+b)*(L*(u.length+1)) ∧ width R ≤ b*(2*L) ∧
    Tape.inspect u r x A W Q R

theorem certificate (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (a : Global.adequate k x r) (y : result k x A) : compact u k x r A := by
  obtain ⟨P,w,t⟩ := a
  obtain ⟨s,j,_,_,_,g,_⟩ := necessary h v d y
  have b : policy u.toFinset k (rule k x A) :=
    fun _ => obeys h v d (bounded k x A) g
  have m := List.mem_toFinset.mp (s y.2.1.1)
  have l : u ≠ [] := List.ne_nil_of_mem m
  obtain ⟨W,f,z⟩ := reprice v d l t
  obtain ⟨R,q,n,p⟩ := combined v d l b z
  let _ : NeZero (period u.toFinset) := ⟨period_ne (v ▸ proper k x)⟩
  have e := reconcile h v d W p
  refine ⟨W,balancing u r W,R,f,?_,q,?_⟩
  · rw [balancing_width]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left f 2)
  rw [inspect_iff u r x A _ _ _ d v]
  exact ⟨s,j,m,⟨n,e⟩,detects h v d e s j.le y.2.2.1.1⟩

theorem no_loss (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup) :
    compact u k x r A ↔ result k x A ∧ Global.adequate k x r := by
  refine ⟨?_,fun t => certificate h v d t.2 t.1⟩
  rintro ⟨W,Q,R,_,_,_,p⟩
  exact (same_depth h v d).mp ⟨W,Q,R,p⟩

theorem by_width (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup) :
    IsLeast (largestModulus k) x ↔ ∃ A, compact u k x (k+1) A := by
  simp only [by_support,no_loss h v d,Global.enough,and_true]

theorem returns (h : 5 ≤ k) (d : u.Nodup) (l : u.toFinset = stock k x) :
    (∃ A, compact u k x (k+1) A) ↔ x = (erdos_1189.parts.ii.answer k).1 := by
  rw [←by_width (by omega) l d,Tape.exact_threshold (by omega) d l]
  exact Tape.returns h d l

end
end Erdos1189.Compression
