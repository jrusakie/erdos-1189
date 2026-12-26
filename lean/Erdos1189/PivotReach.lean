import Erdos1189.PivotPriority
namespace Erdos1189.Pivot
open Finset Matrix Erdos1189.Register Erdos1189.Hankel
noncomputable section
open scoped Classical
variable {K α ι : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Reachable columns are supplied by their suffixes and reachable
rows by their reversed prefixes. The only expansion is by one letter
from a retained word. A monotone cost need not be additive. -/

variable [Fintype ι]

abbrev Price (d : ℕ → Finset α) := ∀ u, Letters d u → ℚ
abbrev States (K ι : Type) (d : ℕ → Finset α) := ∀ u, Letters d u → ι → K

def ordered (c : Price d) :=
  ∀ (u : List ℕ) (i : ℕ) (t : ↥(d i)) (a b : Letters d u),
    c u a ≤ c u b → c (i::u) (join t a) ≤ c (i::u) (join t b)

def advance (f : States K ι d) :=
  ∀ (u : List ℕ) (i : ℕ) (t : ↥(d i)),
    ∃ B : (ι → K) →ₗ[K] (ι → K), ∀ b : Letters d u, f (i::u) (join t b) = B (f u b)

def extend (i : ℕ) (l : List (Letters d u)) : List (Letters d (i::u)) :=
  (univ : Finset ↥(d i)).toList.flatMap fun t => l.map (join t)

def bank (f : States K ι d) (c : Price d) : (u : List ℕ) → List (Letters d u)
  | [] => choose (f []) (c []) [nil d]
  | i::u => choose (f (i::u)) (c (i::u)) (extend i (bank f c u))

theorem length (f : States K ι d) (c : Price d) (u : List ℕ) :
    (bank f c u).length ≤ Fintype.card ι := by
  cases u <;> rw [bank] <;> exact bounded ..

theorem trials (f : States K ι d) (c : Price d) (u : List ℕ) (i : ℕ) :
    (extend i (bank f c u)).length ≤ (d i).card * Fintype.card ι := by
  have t := Nat.mul_le_mul_left (d i).card (length f c u)
  simpa [extend,List.length_flatMap,Function.comp_def] using t

theorem propagate {f : States K ι d} {c : Price d} (h : advance f) (s : ordered c)
    (b : Letters d u) (g : (ι → K) →ₗ[K] K) (z : g (f u b) ≠ 0) :
    ∃ a ∈ bank f c u, c u a ≤ c u b ∧ g (f u a) ≠ 0 := by
  induction u generalizing g with
  | nil =>
    rw [bank]
    have q : b = nil d := rfl
    subst b
    exact substitute (c []) g List.mem_cons_self z
  | cons i u ih =>
    let t : ↥(d i) × Letters d u := b
    obtain ⟨B,e⟩ := h u i t.1
    change g (f (i::u) (join t.1 t.2)) ≠ 0 at z
    rw [e] at z
    obtain ⟨a,m,l,r⟩ := ih t.2 (g.comp B) z
    have j : join t.1 a ∈ extend i (bank f c u) :=
      List.mem_flatMap.mpr ⟨_,mem_toList.mpr (mem_univ t.1),List.mem_map.mpr ⟨a,m,rfl⟩⟩
    have q : g (f (i::u) (join t.1 a)) ≠ 0 := by rw [e]; exact r
    obtain ⟨w,n,p,y⟩ := substitute (c (i::u)) g j q
    exact ⟨w,by rwa [bank],p.trans (s u i t.1 a t.2 l),y⟩

end
end Erdos1189.Pivot
