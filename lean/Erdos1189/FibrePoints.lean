import Erdos1189.FullColumns
/-! Points at the least feasible cardinality and their private challenges. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}


def Serves (a : Z → ℕ → K) (S : Finset ℕ) (t : ℕ → K) :=
  ∀ z, ∃ i ∈ S, t i = a z i

def First (a : Z → ℕ → K) (k : ℕ) (U : Finset ℕ) :=
  ∀ S ⊆ U, ∀ t, Serves a S t → k ≤ S.card

structure Fits (a : Z → ℕ → K) (k : ℕ) (U S : Finset ℕ) (t : ℕ → K) : Prop where
  inside : S ⊆ U
  size : S.card = k
  on : ∀ i ∈ S, t i ≠ 0
  off : ∀ i ∉ S, t i = 0
  hits : Serves a S t

structure Singles (a : Z → ℕ → K) (S : Finset ℕ) (t : ℕ → K) (h : ℕ → Z) : Prop where
  picks : ∀ i ∈ S, t i = a (h i) i
  only : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → t j ≠ a (h i) j

theorem private_hit (p : First a k U) (v : Fits a k U S t) (m : i ∈ S) :
    ∃ z, t i = a z i ∧ ∀ j ∈ S, j ≠ i → t j ≠ a z j := by
  by_contra g
  have y : Serves a (S.erase i) t := by
    intro z
    obtain ⟨j,l,e⟩ := v.hits z
    by_cases q : j = i
    · subst j
      by_contra r
      exact g ⟨z,e,fun b m h f => r ⟨b,mem_erase.mpr ⟨h,m⟩,f⟩⟩
    exact ⟨j,mem_erase.mpr ⟨q,l⟩,e⟩
  exact (card_erase_lt_of_mem m).not_ge ((le_of_eq v.size).trans
    (p _ ((erase_subset ..).trans v.inside) _ y))

theorem singles [Nonempty Z] (p : First a k U) (v : Fits a k U S t) :
    ∃ h, Singles a S t h := by
  choose h g w using fun i m => private_hit p v (i:=i) m
  exact ⟨fun i => if m : i ∈ S then h i m else Classical.arbitrary _,
    fun i m => by simpa [m] using g i m,fun i m => by simpa [m] using w i m⟩

omit [Field K] in
theorem erase_fails (f : First a (k+1) U) (s : T ⊆ U) : ¬ Hittable a k T := by
  rintro ⟨S,h,t,b,g⟩
  exact (Nat.not_succ_le_self k) ((f S (h.trans s) b g).trans t)

end
end Erdos1189.Fibre
