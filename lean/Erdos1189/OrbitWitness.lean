import Erdos1189.OrbitMark
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! A concrete placement for the optimizer, plus failure of every
placement of each one-label deletion. -/

theorem realizes_of (v : legal u) (s : S ⊆ u.toFinset) (f : covers S a) :
    realizes S a := by
  intro z
  have t := Nat.pos_of_ne_zero (period_ne v)
  obtain ⟨i,m,e⟩ := f (rep (-z) t).val
  have y : (i : ℤ) ∣ period u.toFinset := by exact_mod_cast divides_period (s m)
  have g := ((rep_modEq (-z) t).symm.of_dvd y).neg
  rw [neg_neg] at g
  exact ⟨i,m,g.trans ((divisible _ _ _).mp e)⟩

theorem recovered (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup)
    (v : legal u) (s : S ⊆ u.toFinset) (h : IsCoveringSet S) :
    realizes S (marking u ξ S) ∧ ∀ j ∈ u, marking u ξ S j < j := by
  obtain ⟨a,q,t⟩ := from_integers v s h
  have g : extension S u.toFinset u (fun _ => 0) :=
    ⟨a,t,fun i m => q i (List.mem_toFinset.mpr m),
      fun _ m b => (b (List.mem_toFinset.mp m)).elim⟩
  obtain ⟨f,l⟩ := filled η d v s Subset.rfl d (fun _ _ => rfl) (fun _ m => size v m) g
  exact ⟨realizes_of v s f,l⟩

def labels (k : ℕ) := sites k (heightBound k)

def marks (k : ℕ) :=
  marking (labels k) (Complex.exp (2 * Real.pi * Complex.I / period (labels k).toFinset)) (best k)

theorem answer (h : 5 ≤ k) :
    realizes (best k) (marks k) ∧ (best k).card = k ∧
    (∀ i ∈ best k, ∀ b : ℕ → ℤ, ∃ z : ℤ, ∀ m ∈ (best k).erase i, ¬ z ≡ b m [ZMOD m]) ∧
    IsLeast (largestModulus k) (Transport.Direct.height (best k)) := by
  obtain ⟨i,t,l⟩ := optimal h
  obtain ⟨d,v,c⟩ := site_ok k (heightBound k)
  obtain ⟨_,x,y⟩ := present.mp (enough h)
  have f : best k ⊆ (labels k).toFinset :=
    (Profile.kept i t.le (fun _ m => (Transport.Direct.below_height m).trans
      ((l.2 x).trans y))).trans c
  refine ⟨(recovered (Complex.isPrimitiveRoot_exp _ (period_ne v)) d v f i.1).1,t,?_,l⟩
  intro j m b
  by_contra! p
  exact (attained h).2.2.1 j m ⟨fun _ z => i.1.1 _ (mem_erase.mp z).2,b,p⟩

end
end Erdos1189.Orbit
