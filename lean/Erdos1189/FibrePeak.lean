import Erdos1189.FibreMonomial
/-! A decoupling polynomial for each point, one private challenge per used label. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}


open Row

def atGround (x : Chain K Z) := ground x = x

theorem term_ground (b : Index) : atGround (cell (K:=K) (Z:=Z) b []) := by
  rw [atGround,ground_cell,ite_eq_left rfl]

theorem closed (g : atGround x) : delta a k u x = 0 := by
  rw [←show ground x = x from g]
  clear g
  induction x using build with
  | h0 => simp
  | add s t v w => simp only [map_add,v,w,add_zero]
  | mul t b l => cases l <;> simp [ground_cell]

theorem product_ground (g : atGround x) : atGround (product a k z v x) := by
  rw [atGround,ground_row,g]

theorem product_valid (g : Legal U k x) (q : ∀ i ∈ v, i ∈ U) :
    Legal U k (product a k z v x) := by
  induction v with
  | nil => exact g
  | cons i v ih =>
    rw [product_cons]
    exact (ih (fun _ m => q _ (List.mem_cons_of_mem _ m))).act (q i (by simp)) (a z i)

theorem product_made (g : Made a k u x) (q : ∀ i ∈ v, i ∈ u) :
    Made a k u (product a k z v x) := by
  induction v with
  | nil => exact g
  | cons i v ih =>
    rw [product_cons]
    exact (ih (fun _ m => q _ (List.mem_cons_of_mem _ m))).move (q i (by simp)) (a z i)

theorem whole_row (g : Legal u.toFinset k x) (q : atGround x) (z : Z) :
    Made a k u (product a k z u x) :=
  ⟨_,g.tagged z,by rw [delta_tag,closed q,map_zero,sub_zero]⟩

def factorsOf (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) (S : Finset ℕ) (h : ℕ → Z) :
    List ℕ → Chain K Z
  | [] => cell (stepAll S) []
  | i::v => product a k (h i) (u.erase i) (factorsOf a k u S h v)

def peak (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) (S : Finset ℕ) (h : ℕ → Z) :=
  factorsOf a k u S h (S.sort (· ≤ ·))

theorem face_valid (q : Fits a k u.toFinset S t) (v : List ℕ) :
    Legal u.toFinset k (factorsOf a k u S h v) := by
  induction v with
  | nil =>
    rw [factorsOf]
    exact .term (by rw [Valid,stepAll_set]; exact ⟨q.inside,q.size.le⟩)
  | cons i v ih =>
    exact product_valid ih (fun _ m => List.mem_toFinset.mpr (List.erase_subset m))

theorem face_ground (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) (S : Finset ℕ) (h : ℕ → Z)
    (v : List ℕ) : atGround (factorsOf a k u S h v) := by
  induction v with
  | nil => exact term_ground _
  | cons i v ih => exact product_ground ih

theorem face_degree (d : u.Nodup) (v : List ℕ) (i : ℕ) :
    Below i (v.length + if i ∈ S ∧ i ∉ v then 1 else 0) (factorsOf a k u S h v) := by
  induction v with
  | nil =>
    rw [factorsOf]
    exact Below.atom (by simp [Row.stepAll_at]) _
  | cons j v ih =>
    rw [factorsOf,List.length_cons]
    apply (ih.row (d.erase j) _ _ _).mono
    by_cases w : i = j
    · subst j
      simp only [d.not_mem_erase, List.mem_cons, true_or, not_true_eq_false, and_false,
        ↓reduceIte]
      split <;> omega
    · simp only [List.mem_cons,w,false_or]
      split <;> split <;> omega

theorem peak_degree (q : Fits a k u.toFinset S t) (d : u.Nodup) (m : k ≤ r)
    (i : ℕ) : Below i r (peak a k u S h) := by
  apply (face_degree d _ i).mono
  simp [q.size,m]

end
end Erdos1189.Fibre
