import Erdos1189.EarlySymbol
/-! An injection from translation classes into a small set of candidates. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

theorem stationary (p : 0 < L) (η : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ U, i ∣ L) (f : equalWeight L U E)
    {q q' : Placement L k U} (g : Related q q') :
    code E ξ q = code E ξ q' := by
  obtain ⟨n,w,t,y⟩ := g
  have l : ∀ i ∈ q.val.1, i ∣ L := fun i m => v i (q.property.inside m)
  funext b
  simp only [code,symbol,sample,t,y,shifted_weight p η l w,same_power η (f _ _ b.property).2.2]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (η.ne_zero p.ne')))]

variable {M : Direction E → Panel K L k r u → Panel K L k r u}

def identify (a : u.toFinset.card = k) (p : 0 < L) (η : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ u.toFinset, i ∣ L) (d : u.Nodup) (f : equalWeight L u.toFinset E)
    (m : usable M) :
    Classes L k u.toFinset → ↥(strings (projectedRelations K L k r u) (base K L k r u) M) :=
  Quot.lift (fun q => ⟨code E ξ q,admissible a p η v d f m q⟩)
    (fun _ _ g => Subtype.ext (stationary p η v f g))

theorem identify_inj (a : u.toFinset.card = k) (p : 0 < L) (η : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ u.toFinset, i ∣ L) (d : u.Nodup) (f : equalWeight L u.toFinset E)
    (w : detects u.toFinset L E) (m : usable M) :
    Function.Injective (identify a p η v d f m) := by
  intro X Y z
  obtain ⟨A,rfl⟩ := Quot.mk_surjective X
  obtain ⟨B,rfl⟩ := Quot.mk_surjective Y
  have e : code E ξ A = code E ξ B := congrArg Subtype.val z
  exact separate a p η v f w (fun b c t => congrFun e ⟨(b,c),t⟩)

theorem short_bound (a : u.toFinset.card = k) (p : 0 < L) (η : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ u.toFinset, i ∣ L) (d : u.Nodup) (f : equalWeight L u.toFinset E)
    (w : detects u.toFinset L E) (m : usable M) :
    let S := strings (projectedRelations K L k r u) (base K L k r u) M
    S.Finite ∧ Nat.card (Classes L k u.toFinset) ≤ S.ncard ∧
      S.ncard ≤ dropRank (fixedWindow K L k (r+1) u) (projectedRelations K L k r u) := by
  let _ := finite_panel K L k r d
  intro S
  have g : S.Finite := finite_strings ..
  let _ := g.fintype
  refine ⟨g,?_,string_limit ..⟩
  rw [←Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective _ (identify_inj a p η v d f w m)

theorem full_grade (a : u.toFinset.card = k) (p : 0 < L) (η : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ u.toFinset, i ∣ L) (d : u.Nodup) (f : equalWeight L u.toFinset E)
    (w : detects u.toFinset L E) (m : usable M) (g : First (Phase.marks L ξ) k u.toFinset)
    (t : k ≤ r) : Function.Bijective (identify a p η v d f m) := by
  obtain ⟨b,h,s⟩ := short_bound a p η v d f w m
  let _ := b.fintype
  rw [projected_number v p η g d t] at s
  rw [Nat.bijective_iff_injective_and_card,Nat.card_coe_set_eq]
  exact ⟨identify_inj a p η v d f w m,le_antisymm h s⟩

end
end Erdos1189.Spectral
