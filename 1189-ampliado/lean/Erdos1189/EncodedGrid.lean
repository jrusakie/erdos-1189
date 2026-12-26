import Erdos1189.SeparateSpan
import Erdos1189.OneCover
/-! Use rational labels for the residue classes on the original integer grid. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical
variable {Z : Type} {a : Z → ℕ → ℚ} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain ℚ Z}

open Grid
def marks (H : Finset ℕ) (z : H) (i : ℕ) : ℚ := ((z.val % i + 1 : ℕ) : ℚ)
theorem marks_nonzero (H : Finset ℕ) (z : H) (i : ℕ) : marks H z i ≠ 0 := by
  unfold marks
  exact_mod_cast Nat.succ_ne_zero (z.val % i)

theorem encoded {H : Mask} (v : ∀ i ∈ U, 0 < i) :
    Hittable (marks H) k U ↔ ∃ S ⊆ U, S.card ≤ k ∧ Possible H S := by
  constructor
  · rintro ⟨S,h,t,f,g⟩
    let r (i : ℕ) := if q : ∃ n : ℕ, n < i ∧ f i = ((n+1 : ℕ) : ℚ)
      then q.choose else 0
    refine ⟨S,h,t,r,?_,?_⟩
    · intro i m
      unfold r
      split
      next q => exact q.choose_spec.1
      · exact v _ (h m)
    · intro z m
      obtain ⟨i,p,e⟩ := g ⟨z,m⟩
      change f i = ((z%i+1:ℕ) : ℚ) at e
      have q : ∃ n : ℕ, n < i ∧ f i = ((n+1 : ℕ) : ℚ) :=
        ⟨z%i,Nat.mod_lt _ (v _ (h p)),e⟩
      refine ⟨i,p,?_⟩
      rw [show r i = q.choose from dite_eq_left q]
      exact Nat.succ.inj (Nat.cast_injective (R:=ℚ) (e.symm.trans q.choose_spec.2))
  · rintro ⟨S,h,t,r,_,w⟩
    refine ⟨S,h,t,fun i => ((r i + 1 : ℕ) : ℚ),?_⟩
    intro z
    obtain ⟨i,m,e⟩ := w _ z.property
    exact ⟨i,m,by simp [marks,e]⟩

def exclude (H U : Mask) (k r : ℕ) :=
  certificate (marks H) k (U.sort (· ≤ ·)) r

theorem exclude_iff {H : Mask} (v : ∀ i ∈ U, 0 < i) :
    exclude H U k k ↔ ¬∃ S ⊆ U, S.card ≤ k ∧ Possible H S := by
  rw [exclude,certificate_iff (marks_nonzero H) (sort_nodup _ _),sort_toFinset,encoded v]

theorem exclude_early {H : Mask} (v : ∀ i ∈ U, 0 < i) (e : exclude H U k r) :
    ¬∃ S ⊆ U, S.card ≤ k ∧ Possible H S := by
  intro h
  have g : Hittable (marks H) k (U.sort (· ≤ ·)).toFinset := by
    rw [sort_toFinset,encoded v]
    exact h
  exact g.separate _ e

theorem exclude_all (v : ∀ i ∈ U, 1 < i) :
    exclude (range (period U)) U k k ↔
      ¬∃ S ⊆ U, S.card ≤ k ∧ IsCoveringSet S := by
  rw [exclude_iff (fun i h => Nat.zero_lt_one.trans (v i h))]
  exact not_congr (exists_congr fun S => and_congr_right fun s =>
    and_congr_right fun _ => period_iff v s)

end
end Erdos1189.Span
