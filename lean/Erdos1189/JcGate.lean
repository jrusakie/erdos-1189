import Erdos1189.HgTree

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

namespace Pruned
open Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {f : Probe}

/-!
A single scan on the upper list already decides which prospective
upper lists can still cover. The same flags start the greedy descent.
The first field is the original report. The others are the permission
to try a pivot and the number of failed scans on lists of size at least k.
-/

def gate (f : Probe) (k : ℕ) (D : Mask) : Report × Mask × ℕ :=
  if edge k < D.card then ((some D,0),D,0)
  else
    let F := front k D
    if none ∈ f k F then ((some F,{F}),∅,0)
    else
      let ans := f k D
      let P := removable D ans
      let s : Report :=
        if none ∈ ans then
          if h : P.Nonempty then Fixed.charge D (fall f k (D.card-k) (D.erase (P.min' h)))
          else (some D,{D})
        else (none,{D})
      ((if s.1 = some D ∧ k < D.card then none else s.1,F ::ₘ s.2),
        P,if none ∈ ans then 0 else 1)

theorem gate_eq (h : k ≤ D.card) : (gate f k D).1 = node f k D := by
  rw [node, show D.card+1-k = D.card-k+1 by omega, fall, gate]
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem kernel_win (v : ∀ i ∈ D, 1 < i) :
    IsCoveringSet (kernel D) ↔ IsCoveringSet D := by
  refine ⟨fun h => extend_cover h v (shrink _), fun h => ?_⟩
  obtain ⟨A,u,w⟩ := reduce_to_irreducible h
  exact extend_cover w.1 (fun _ m => v _ (shrink _ m)) (preserve w u)

theorem suitable (t : FixedTest f) (v : ∀ i ∈ D, 1 < i) (r : Good k R D)
    (z : (gate f k D).1.1 = some G) (s : G ⊆ D) {d : ℕ} (a : d ∈ G \ R) :
    d ∈ (gate f k D).2.1 ↔ edge k < D.card ∨ IsCoveringSet (branch G R D d).2 := by
  obtain ⟨i,m⟩ := mem_sdiff.mp a
  change _ ↔ _ ∨ IsCoveringSet (kernel (D.erase d))
  rw [kernel_win (fun j y => v j (mem_erase.mp y).2)]
  by_cases h : edge k < D.card
  · simp [gate,h,s i]
  by_cases u : none ∈ f k (front k D)
  · have g : front k D = G := by simpa [gate,h,u] using z
    exact (m (r.2.2 (g.symm ▸ i))).elim
  simp only [gate,h,↓reduceIte,u,removable,mem_filter,(t k D v).2 d,s i,
    true_and,false_or]

theorem miss_eq (t : FixedTest f) (v : ∀ i ∈ D, 1 < i) :
    (gate f k D).2.2 = if edge k < D.card ∨ IsCoveringSet D then 0 else 1 := by
  by_cases h : edge k < D.card
  · simp [gate,h]
  by_cases u : none ∈ f k (front k D)
  · have w := extend_cover ((t _ _ (fun j m => v j (mem_inter.mp m).1)).1.mp u)
      v (show front k D ⊆ D from inter_subset_left)
    simp [gate,h,u,w]
  simp [gate,h,u,(t k D v).1]

end Pruned

end Erdos1189.Sieved
