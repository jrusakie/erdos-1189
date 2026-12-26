import Erdos1189.RegisterRemainder
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}
open Erdos1189.Register

/-! Encode three local alphabets. A word can always be restricted to
the used sites without affecting the value. -/

abbrev Letter := ℕ × ℕ × ℕ
abbrev Plain (k : ℕ) := Machine (FieldAt k) ℕ
abbrev Decorated (k : ℕ) := Machine (FieldAt k) Letter

def alphabet (r i : ℕ) : Finset Letter := power r i ×ˢ token i ×ˢ digit i

def letters (e c z : Index) (i : ℕ) : Letter := (e i,c i,z i)

def localize (u : List ℕ) (g : ℕ → ℕ) : Index :=
  ⟨u.toFinset.filter (fun i => g i ≠ 0),fun i => if i ∈ u then g i else 0,by
    intro i
    by_cases v : i ∈ u <;> simp [v]⟩

theorem localize_at (g : ℕ → ℕ) (m : i ∈ u) : localize u g i = g i := by
  simp [localize,m]

theorem localize_mem {a : ℕ → Finset ℕ} {g : ℕ → ℕ} (d : u.Nodup) (h : accepts a u g) :
    localize u g ∈ opts a u :=
  (opts_iff d).mpr ⟨filter_subset _ _,fun i m => (localize_at g m).symm ▸ h i m⟩

theorem ext_index (s : e.support ⊆ u.toFinset) (t : b.support ⊆ u.toFinset)
    (h : ∀ i ∈ u, e i = b i) : e = b := by
  ext i
  by_cases v : i ∈ u
  · exact h i v
  rw [off s v,off t v]

theorem singles (M : Plain k) (d : u.Nodup) (r : ℕ) :
    zeroTest M (power r) u ↔ ∀ e ∈ opts (power r) u, score M u e = 0 := by
  refine ⟨fun h e m => h _ ((opts_iff d).mp m).2,?_⟩
  intro t a g
  rw [←score_ext M (show ∀ i ∈ u, localize u a i = a i from fun _ m => localize_at a m)]
  exact t _ (localize_mem d g)

theorem triples (M : Decorated k) (d : u.Nodup) (r : ℕ) :
    zeroTest M (alphabet r) u ↔
      ∀ e ∈ opts (power r) u, ∀ c ∈ opts token u, ∀ z ∈ opts digit u,
        score M u (letters e c z) = 0 := by
  constructor
  · intro l e f c g z h
    exact l _ (fun i m => mem_product.mpr ⟨((opts_iff d).mp f).2 _ m,mem_product.mpr
      ⟨((opts_iff d).mp g).2 _ m,((opts_iff d).mp h).2 _ m⟩⟩)
  intro w a g
  have t := w (localize u (fun i => (a i).1))
    (localize_mem d (fun i m => (mem_product.mp (g _ m)).1))
    (localize u (fun i => (a i).2.1))
    (localize_mem d (fun i m => (mem_product.mp (mem_product.mp (g _ m)).2).1))
    (localize u (fun i => (a i).2.2))
    (localize_mem d (fun i m => (mem_product.mp (mem_product.mp (g _ m)).2).2))
  refine Eq.trans (score_ext M ?_) t
  intro i m
  simp [letters,localize_at _ m]

end
end Erdos1189.Tape
