import Erdos1189.CyclicShift
/-! Read the unit cube in the group algebra of the prime power. -/
namespace Erdos1189.Camino
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r z p q : ℕ} {a f : ℕ → ℕ} {U X Y : Finset ℕ}
    {u : List ℕ} {b c : Index} {ξ : K} {C : Col}

def liftWord (g : Index → Shift K m) (Z : Type) : Chain K Z →ₗ[K] Shift K m :=
  Finsupp.linearCombination K (fun t => g t.1)

theorem lift_cell (g : Index → Shift K m) :
    liftWord g Z (cell b []) = g b := by
  rw [liftWord,cell,Finsupp.linearCombination_single,one_smul]

theorem lift_shift (g : Index → Shift K m) (Z : Type) (h : ∀ b c, g (b+c) = g b * g c)
    (t : U.card ≤ k) (v : i ∈ U) (s : ∀ y ∈ C, y.1.support ⊆ U) :
    liftWord g Z (parse K Z (shift k i C)) = g (step i 1) * liftWord g Z (parse K Z C) := by
  induction C with
  | nil => simp [parse,shift]
  | cons y C ih =>
    rcases y with ⟨b,r⟩
    have d : (put i 1 b).support.card ≤ k := by
      rw [put_eq,plus_support,step_support (by decide : 0 < 1)]
      exact (card_le_card (union_subset (s _ List.mem_cons_self) (singleton_subset_iff.mpr v))).trans t
    rw [shift,ite_eq_left d,parse,parse,map_add,map_add,map_smul,map_smul,lift_cell,lift_cell,
      ih (fun y z => s y (List.mem_cons_of_mem _ z)),mul_add,put_eq,h,mul_smul_comm,
      mul_comm (g b)]

theorem lift_cube (g : Index → Shift K m) (Z : Type) (h : ∀ b c, g (b+c) = g b * g c)
    (t : U.card ≤ k) (s : b.support ⊆ U) (v : u.toFinset ⊆ U) (d : u.Nodup) :
    liftWord g Z (parse K Z (vertices k b u)) =
      (∏ i ∈ u.toFinset, (1 + g (step i 1))) * g b := by
  induction u with
  | nil => simp [vertices,parse,lift_cell]
  | cons i u ih =>
    obtain ⟨a,f⟩ := List.nodup_cons.mp d
    rw [List.toFinset_cons] at v ⊢
    obtain ⟨r,j⟩ := insert_subset_iff.mp v
    have w : ∀ y ∈ vertices k b u, y.1.support ⊆ U := by
      rintro ⟨c,z⟩ l p e
      have once := ((Phase.vertex f ((card_le_card s).trans t)).mp l).2.2 p
      rcases once with q|⟨q,_⟩
      · exact s (Finsupp.mem_support_iff.mpr (q ▸ (Finsupp.mem_support_iff.mp (show p ∈ c.support from e))))
      exact j (List.mem_toFinset.mpr q)
    rw [vertices,parse_append,map_add,lift_shift g Z h t r w,ih j f,
      prod_insert (by simpa using a),add_mul,one_mul,add_mul,mul_assoc,add_comm]

end
end Erdos1189.Camino
