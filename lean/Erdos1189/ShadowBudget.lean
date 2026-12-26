import Erdos1189.ShadowCharacters
namespace Erdos1189.Barrier
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {P : Collection}

/-! No record at this depth, even on an ambient stock with other winners. -/

variable [NeZero p] {t : ↥U → ZMod p} {a : ℕ → ℕ}

theorem excludes (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ D, 1 < i)
    (q : distinct t) (h : walks (period U) t r) (y : punctured (period U) t a)
    (size : U.card ≤ k) (s : U ⊆ D) (u : unblocked P U)
    (φ : R →+* K) {w : Index → R} (b : confirms k r D P w) : False :=
  obstruction _ η v size (compatible η (fun i m => v i (s m)) q h y)
    (initial _ _ _ q _) φ b s u

theorem embedded (q : distinct t) (h : walks (period U) t r)
    (y : punctured (period U) t a) (sub : U ⊂ A) (irr : IsIrreducibleCoveringSet A)
    (size : A.card ≤ k) (bound : ∀ i ∈ A, i ≤ x)
    {w : Index → FieldAt k} (b : record k x r P w) : False := by
  have v := sub.1.trans (present irr size bound)
  let R := FieldAt k
  let _ : NeZero (period U : R) := ⟨by
    intro f
    have d : period U ∣ period (stock k x) := lcm_dvd fun _ m => divides_period (v m)
    obtain ⟨l,e⟩ := d
    apply permitted k x
    change (period (stock k x) : R) = 0
    rw [e,Nat.cast_mul,f,zero_mul]⟩
  have j : unblocked P U := fun S m g =>
    irr.2 _ ⟨g.trans sub.1,fun e => sub.2 (e.trans g)⟩ (b.1.1 _ m).2.2
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R) (period U)
  exact excludes η (proper k x) q h y ((card_le_card sub.1).trans size) v j
    (algebraMap R _) b.2

omit [NeZero p] in
theorem full_walks (L : ℕ) (v : ∀ c ≠ 0, ∃ i, t i = c)
    (u : ∀ i, t i ≠ 0 → ∀ n : ℕ, 1 ≤ n → n ≤ r+1 →
      t i ≠ (n : ZMod p) * ((L/i.val : ℕ) : ZMod p)) : walks L t r := by
  intro i h n w
  have g : move L t i n ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with rfl|b
    · simpa [move] using h
    exact sub_ne_zero.mpr (u i h n b w)
  obtain ⟨j,l⟩ := v _ g
  exact ⟨j,l,l.symm ▸ g⟩

end
end Erdos1189.Barrier
