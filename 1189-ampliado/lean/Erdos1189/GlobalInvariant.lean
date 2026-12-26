import Erdos1189.GlobalPair
namespace Erdos1189.Global
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive Erdos1189.Cross
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}
variable [DecidableEq R] {G : Frame R} {J : Finset Index}

/-! A related invariant now keeps all earlier tested equations.
Their coefficients may be changed at any support. -/

def maintains (U : Mask) (k r : ℕ) (P : Collection) (B₀ B : Raw R) (G : Frame R) (H J : Finset Index) :=
  located H J G ∧ (∀ i ∈ H, openRow U k r P i) ∧ (∀ b ∈ J, boxColumn U r b) ∧
  (∀ t ∉ J, weight B t = weight B₀ t) ∧
  (∀ i ∈ H, byCol r i B = target R i ∧ ∀ t, valAt r G i t = 0) ∧
  (∀ b ∈ J, ∀ i, valAt r G i b = 0) ∧
  H.card = G.length ∧ J.card = G.length

theorem starts (U : Mask) (k r : ℕ) (P : Collection) (B : Raw R) : maintains U k r P B B [] ∅ ∅ := by
  simp [maintains,located]

theorem new_row (g : maintains U k r P A₀ B G H J)
    (n : amountDue r (weight B) e ≠ target R e) : e ∉ H := by
  intro m
  rw [←Cross.charge] at n
  exact n (g.2.2.2.2.1 e m).1

theorem new_column (g : maintains U k r P A₀ B G H J)
    (n : valAt r G e b ≠ 0) : b ∉ J :=
  fun m => n (g.2.2.2.2.2.1 b m e)

theorem allowed (g : maintains U k r P A₀ B G H J) (p : openRow U k r P e) :
    confined (openRow U k r P) (rowAt r e G) := by
  intro i m
  rcases mem_insert.mp (row_keys g.1 r e i m) with rfl|a
  · exact p
  exact g.2.1 i a

theorem improved (g : maintains U k r P A₀ B G H J)
    (p : openRow U k r P e) (l : boxColumn U r b) (q : valAt r G e b ≠ 0) :
    maintains U k r P A₀ (change r G e b B) (Cross.advance r G e b) (insert e H) (insert b J) := by
  have v := new_column g q
  have u : e ∉ H := fun m => q ((g.2.2.2.2.1 e m).2 b)
  obtain ⟨t,a,d,w,f,y,h,j⟩ := g
  refine ⟨located_next t r e b,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i z
    rcases mem_insert.mp z with rfl|m
    · exact p
    exact a i m
  · intro i z
    rcases mem_insert.mp z with rfl|m
    · exact l
    exact d i m
  · intro i z
    have x : weight (direction r G e b) i = 0 :=
      Classical.byContradiction fun m => z (on_key (pivot_keys t r e b) m)
    rw [change,weight_deduct,x,mul_zero,sub_zero,w _ (fun m => z (mem_insert_of_mem m))]
  · intro i z
    rcases mem_insert.mp z with rfl|m
    · exact ⟨Cross.fixed q,zero_row q⟩
    obtain ⟨p',y'⟩ := f i m
    exact ⟨by simp [changes,p',y'],fun c => by simp [Cross.advances,y']⟩
  · intro i z
    rcases mem_insert.mp z with rfl|m
    · exact zero_column q
    intro c
    simp [Cross.advances,y i m]
  · simp [Cross.advance,u,h]
  simp [Cross.advance,v,j]

end Erdos1189.Global
