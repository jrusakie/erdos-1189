import Erdos1189.OrbitBasis
import Mathlib.RingTheory.RootsOfUnity.Complex
/-! Distinct residues are exactly the distinct character values. -/
namespace Erdos1189.Phase
open Finset Erdos1189.Span
variable {K : Type} [Field K] {Z : Type} {ξ : K} {u v : List ℕ} {S T U : Finset ℕ}
    {L k m i j n r d z : ℕ} {b c : Index} {l : List Z} {x y w : Chain K Z}

open Grid

theorem encoded (p : 0 < L) (h : IsPrimitiveRoot ξ L) (v : ∀ i ∈ U, i ∣ L) :
    Hittable (marks L ξ) k U ↔ ∃ S ⊆ U, S.card ≤ k ∧ Possible (range L) S := by
  constructor
  · rintro ⟨S,t,g,f,y⟩
    classical
    let r (i : ℕ) := if q : ∃ n : ℕ, n < i ∧ f i = letter L ξ n i
      then q.choose else 0
    refine ⟨S,t,g,r,?_,?_⟩
    · intro i m
      unfold r
      split
      next q => exact q.choose_spec.1
      · exact Nat.pos_of_dvd_of_pos (v _ (t m)) p
    · intro z m
      obtain ⟨i,a,e⟩ := y ⟨z,m⟩
      change f i = letter L ξ z i at e
      have s := v i (t a)
      have l := Nat.mod_lt z (Nat.pos_of_dvd_of_pos s p)
      have q : ∃ n : ℕ, n < i ∧ f i = letter L ξ n i :=
        ⟨z%i,l,e.trans (letter_mod h p s).symm⟩
      refine ⟨i,a,?_⟩
      rw [show r i = q.choose from dite_eq_left q]
      exact letter_inj h p s l q.choose_spec.1
        ((letter_mod h p s).trans (e.symm.trans q.choose_spec.2))
  · rintro ⟨S,t,g,r,_,w⟩
    refine ⟨S,t,g,fun i => letter L ξ (r i) i,?_⟩
    intro z
    obtain ⟨i,m,e⟩ := w _ z.property
    refine ⟨i,m,?_⟩
    dsimp only [marks]
    rw [←e,letter_mod h p (v _ (t m))]

theorem marks_nonzero (h : ξ ≠ 0) (L : ℕ) (z : ↥(range L)) (i : ℕ) :
    marks L ξ z i ≠ 0 := letter_ne h

theorem full (p : 0 < L) (v : ∀ i ∈ U, i ∣ L) :
    rejects L k k (U.sort (· ≤ ·)) = true ↔
      ¬∃ S ⊆ U, S.card ≤ k ∧ Possible (range L) S := by
  have h := Complex.isPrimitiveRoot_exp L p.ne'
  rw [rank_iff p h (sort_nodup _ _),
    certificate_iff (marks_nonzero (h.ne_zero p.ne') L) (sort_nodup _ _),
    sort_toFinset,encoded p h v]

theorem partial_test (p : 0 < L) (v : ∀ i ∈ U, i ∣ L)
    (e : rejects L k r (U.sort (· ≤ ·)) = true) :
    ¬∃ S ⊆ U, S.card ≤ k ∧ Possible (range L) S := by
  have h := Complex.isPrimitiveRoot_exp L p.ne'
  rw [rank_iff p h (sort_nodup _ _)] at e
  intro t
  have w := (encoded p h v).mpr t
  rw [← sort_toFinset U (· ≤ ·)] at w
  exact w.separate _ e

theorem whole (v : ∀ i ∈ U, 1 < i) :
    rejects (period U) k k (U.sort (· ≤ ·)) = true ↔
      ¬∃ S ⊆ U, S.card ≤ k ∧ IsCoveringSet S := by
  rw [full (Nat.pos_of_ne_zero (period_ne v)) (fun _ m => divides_period m)]
  exact not_congr (exists_congr fun S => and_congr_right fun s =>
    and_congr_right fun _ => period_iff v s)
end Erdos1189.Phase
