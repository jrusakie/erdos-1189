import Erdos1189.LsAction

/-! One table of at most sqrt(X) output digits per position. Its
columns are words for the original period, irrespective of how
many users, columns or residues coincide. -/
namespace Erdos1189.Sieved.Meter.Symmetry
open Finset Grid Fixed
open scoped Classical
noncomputable section

variable {D : Mask} {d X : ℕ} {a b c : Grid.Choice}

def code (X : ℕ) (D : Mask) (a b : Grid.Choice) :
    Fin (Nat.sqrt X) → Digits (period D) := fun i j =>
  if h : ∃ d ∈ users D j, index X (users D j) a d = i.val then
    encode (period D) (b h.choose) j
  else encode (period D) 0 j

theorem read (v : ∀ x ∈ D, 1 < x) (t : Moves D a b) {j : Place (period D)}
    (m : d ∈ users D j) (i : Fin (Nat.sqrt X)) (e : index X (users D j) a d = i.val) :
    code X D a b i j = encode (period D) (b d) j := by
  have h : ∃ d ∈ users D j, index X (users D j) a d = i.val := ⟨d,m,e⟩
  rw [code,dite_eq_left h]
  exact same_digit v t h.choose_spec.1 m (h.choose_spec.2.trans e.symm)

def images (D : Mask) (a : Grid.Choice) := (allMarks D).filter (Moves D a)

theorem code_inj (v : ∀ x ∈ D, 1 < x) (s : ∀ x ∈ D, x ≤ X) (a : Grid.Choice) :
    Set.InjOn (code X D a) ↑(images D a) := by
  intro b m c n e
  obtain ⟨u,t⟩ := mem_filter.mp m
  obtain ⟨w,r⟩ := mem_filter.mp n
  funext d
  by_cases hd : d ∈ D
  · apply Nat.ModEq.eq_of_lt_of_lt _ (mem_range.mp (cube_on u d hd))
      (mem_range.mp (cube_on w d hd))
    rw [modEq_iff_digits (period_ne v) (divides_period hd)]
    intro j hj
    have hu : d ∈ users D j := mem_filter.mpr ⟨hd,hj⟩
    let i : Fin (Nat.sqrt X) :=
      ⟨_,index_lt hu (Nat.zero_lt_one.trans (v d hd)) (s d hd) a⟩
    exact (read v t hu i rfl).symm.trans ((congrFun (congrFun e i) j).trans (read v r hu i rfl))
  exact (Fm.cube_zero u hd).trans (Fm.cube_zero w hd).symm

theorem images_le (v : ∀ x ∈ D, 1 < x) (s : ∀ x ∈ D, x ≤ X) (a : Grid.Choice) :
    (images D a).card ≤ (period D)^(Nat.sqrt X) := by
  have q : (images D a).image (code X D a) ⊆ univ := subset_univ _
  have g := card_le_card q
  rw [card_image_of_injOn (code_inj v s a),card_univ,Fintype.card_fun,
    card_digits (period_ne v),Fintype.card_fin] at g
  exact g

/-- Enough even when the generating assignments are not themselves
members of the class to be represented. -/
theorem representatives (v : ∀ x ∈ D, 1 < x) (s : ∀ x ∈ D, x ≤ X)
    {Y R : Finset Grid.Choice} (m : Y ⊆ allMarks D) (h : ∀ b ∈ Y, ∃ a ∈ R, Moves D a b) :
    Y.card ≤ R.card * (period D)^(Nat.sqrt X) := by
  have g : Y ⊆ R.biUnion (images D) := by
    intro b hb
    obtain ⟨a,t,u⟩ := h b hb
    exact mem_biUnion.mpr ⟨a,t,mem_filter.mpr ⟨m hb,u⟩⟩
  exact (card_le_card g).trans (card_biUnion_le_card_mul _ _ _
    (fun a _ => images_le v s a))

end
end Erdos1189.Sieved.Meter.Symmetry
