import Erdos1189.PivotReach
namespace Erdos1189.Pivot
open Finset Matrix Erdos1189.Register Erdos1189.Hankel
noncomputable section
open scoped Classical
variable {K α ι : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Only two reachability lists enter a cut. In particular neither
bank is the set of all prefixes or suffixes by definition. -/

def free (d : ℕ → Finset α) : Price d := fun _ _ => 0

theorem neutral (d : ℕ → Finset α) : ordered (free d) := fun _ _ _ _ _ _ => le_rfl

theorem reaches_right (M : Machine K α) (d : ℕ → Finset α) : advance (right M d) :=
  fun _ i t => ⟨(M.turn i t).mulVecLin,fun _ => rfl⟩

theorem reaches_left (M : Machine K α) (d : ℕ → Finset α) : advance (left M d) :=
  fun _ i t => ⟨(M.turn i t)ᵀ.mulVecLin,fun _ => (mulVec_transpose ..).symm⟩

def probe [Fintype ι] (x : ι → K) : (ι → K) →ₗ[K] K where
  toFun y := x ⬝ᵥ y
  map_add' _ _ := dotProduct_add ..
  map_smul' _ _ := dotProduct_smul ..

def testing (M : Machine K α) (d : ℕ → Finset α) (p : List ℕ) :=
  (bank (left M d) (free d) p).map (fun a => probe (left M d p a))

def pieces (M : Machine K α) (d : ℕ → Finset α) (p u : List ℕ) :=
  solve (right M d u) (testing M d p) (bank (right M d) (free d) u)

theorem parts_le (M : Machine K α) (d : ℕ → Finset α) (p u : List ℕ) :
    (pieces M d p u).length ≤ rankAt M d p u := by
  apply length_le (B:=Hankel.trace M d p) (P:=layer M d p u)
  · intro h m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact ⟨a,fun _ => rfl⟩
  exact fun b _ => lifted M d p u b

theorem determine [Fintype ι] {f : States K ι d} (h : advance f)
    (g : (ι → K) →ₗ[K] K)
    (q : ∀ a ∈ bank f (free d) u, g (f u a) = 0) (b : Letters d u) :
    g (f u b) = 0 := by
  by_contra v
  obtain ⟨a,t,_,m⟩ := propagate h (neutral d) b g v
  exact m (q _ t)

theorem compare_right (g : (M.state → K) →ₗ[K] K) (m : g ∈ testing M d p)
    (b : Letters d u) :
    g (rebuild (pieces M d p u) (right M d u b)) = g (right M d u b) := by
  let h := g.comp (rebuild (pieces M d p u)) - g
  have z (a) (t : a ∈ bank (right M d) (free d) u) : h (right M d u a) = 0 := by
    exact sub_eq_zero.mpr (recovers m t (right M d u) LinearMap.id)
  exact sub_eq_zero.mp (determine (reaches_right M d) h z b)

theorem recover_all (M : Machine K α) (d : ℕ → Finset α) (p u : List ℕ) (b : Letters d u) :
    Hankel.trace M d p (rebuild (pieces M d p u) (right M d u b)) = column M d p u b := by
  let x := right M d u b
  let y := rebuild (pieces M d p u) x
  have z (a) (t : a ∈ bank (left M d) (free d) p) :
      probe (y - x) (left M d p a) = 0 := by
    change (y - x) ⬝ᵥ left M d p a = 0
    rw [dotProduct_comm,dotProduct_sub]
    exact sub_eq_zero.mpr (compare_right (probe (left M d p a))
      (List.mem_map.mpr ⟨a,t,rfl⟩) b)
  ext a
  have j := determine (reaches_left M d) _ z a
  change (y - x) ⬝ᵥ left M d p a = 0 at j
  rw [dotProduct_comm,dotProduct_sub,sub_eq_zero] at j
  exact j

theorem unchanged {x y : M.state → K}
    (h : Hankel.trace M d p x = Hankel.trace M d p y) :
    rebuild (pieces M d p u) x = rebuild (pieces M d p u) y := by
  apply indistinguishable
  intro g t
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp t
  exact congrFun h a

end
end Erdos1189.Pivot
