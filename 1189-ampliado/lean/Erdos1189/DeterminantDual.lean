import Erdos1189.DeterminantTest
import Erdos1189.SweepCertificate
namespace Erdos1189.Barrier
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {P : Collection}

/-! A sufficient obstruction to a simultaneous vector of given depth. -/

variable (g : ↥U → ℕ → ↥U → K)

def shadows (a : Z → ℕ → K) (r : ℕ) :=
  ∀ z, ∃ v : ↥U → K, v ≠ 0 ∧ ∀ (i : ↥U) (n : ℕ), n ≤ r →
    g i (n+1) ⬝ᵥ v = a z i.val * (g i n ⬝ᵥ v)

theorem kills {a : Z → ℕ → K} (t : U.card ≤ k) (s : shadows g a r)
    (n : u.Nodup) (l : u.toFinset = U) :
    Submodule.span K (columns a k u r) ≤ LinearMap.ker (volume g Z) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,w,h,z,rfl⟩
  have e : ∀ i, i ∈ u ↔ i ∈ U := by simp [←l]
  rw [SetLike.mem_coe,LinearMap.mem_ker,difference g a z t n (fun i => (e i).mp) (by rw [←l]; exact w.1)]
  obtain ⟨v,q,f⟩ := s z
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,q,?_⟩
  funext i
  change panel g (a z) u b i ⬝ᵥ v = 0
  have m := (e _).mpr i.property
  rw [panel_row,ite_eq_left m,sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero]
  exact f i _ (h _ m)

theorem blocked (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (t : U.card ≤ k) (s : shadows g (marks (period U) ξ) r)
    (n : u.Nodup) (l : u.toFinset = U) :
    ZeroOn (period U) k r u (volume g ↥(range (period U))) := by
  intro b m
  have b' := space_mem K ↥(range (period U)) (F:=Phase.matrix (period U) k r u)
    (List.mem_map.mpr ⟨b,m,rfl⟩)
  exact (kills g t s n l) (unproject (Nat.pos_of_ne_zero (period_ne v)) η n b')

def normalized := ∀ i j : ↥U, g i 0 j = if i = j then 1 else 0

theorem unit_value (h : normalized g) (Z : Type) :
    volume g Z (cell 0 []) = 1 := by
  have y : panel g 0 [] 0 = 1 := by
    ext i j
    rw [panel_row,ite_eq_right (by simp),Finsupp.zero_apply,h,Matrix.one_apply]
  rw [volume_cell,y,Matrix.det_one]

theorem overdetermined (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (t : U.card ≤ k) (s : shadows g (marks (period U) ξ) r) (d : normalized g)
    (l : Reader K) (a : ∀ e ∈ ledger U k r, l (vector K r e) = target K e) : False := by
  let u := U.sort (· ≤ ·)
  have f : u.Nodup := sort_nodup _ _
  have j : u.toFinset = U := sort_toFinset _ _
  have y := congrArg l (winning_relation K f j _ (blocked g η v t s f j))
  rw [map_sum,map_zero,sum_eq_single_of_mem 0 (origin_mem U k r)] at y
  · rw [map_smul,a 0 (origin_mem ..),unit_value g d] at y
    simp [target] at y
  intro e i h
  rw [map_smul,a e i]
  simp [target,h]

theorem obstruction (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ D, 1 < i)
    (t : U.card ≤ k) (s : shadows g (marks (period U) ξ) r) (d : normalized g)
    (φ : R →+* K) {w : Index → R} (b : confirms k r D P w)
    (u : U ⊆ D) (q : unblocked P U) : False := by
  apply overdetermined g η (fun i m => v i (u m)) t s d (price (fun c => φ (w c)))
  intro e m
  obtain ⟨j,l⟩ := (old_iff u v).mp m
  have h := b e j (fun A a f => q A a (f.trans l))
  rw [read_neighbors]
  simp only [price_cell,←amount_map,h,target_map]

end
end Erdos1189.Barrier
