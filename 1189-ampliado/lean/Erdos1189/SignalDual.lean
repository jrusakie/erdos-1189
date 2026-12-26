import Erdos1189.GapCount
import Erdos1189.TapeCheck
import Erdos1189.CubeAll
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}

/-! The two alternatives at a support, over the rationals. A winning
signal is a relation normalized at the origin. A losing signal is a
solution of the transposed equations for a given right hand side. -/

def relation (S : Mask) (k r : ℕ) (g : Index → ℚ) :=
  ∑ e ∈ ledger S k r, g e • vector ℚ r e = 0

def paid (S : Mask) (k r : ℕ) (w : Index → ℚ) (a : ℚ) :=
  ∀ e ∈ ledger S k r, amountDue r w e = if e = 0 then a else 0

theorem orthogonal (t : relation S k r g) (f : paid S k r w a) : g 0 * a = 0 := by
  have y := congrArg (price w) t
  rw [map_sum,map_zero,sum_eq_single_of_mem 0 (origin_mem S k r)] at y
  · rw [map_smul,read_neighbors] at y
    simpa only [price_cell,f _ (origin_mem S k r),ite_true,smul_eq_mul] using y
  intro e i h
  rw [map_smul,read_neighbors]
  simp only [price_cell,f e i,ite_eq_right h,smul_zero]

def represented (S : Mask) (k r : ℕ) (x : Chain ℚ Unit) :=
  ∃ l : Reader ℚ, ∀ e ∈ ledger S k r, l (vector ℚ r e) = x (e,[])

theorem represents {x : Chain ℚ Unit} (h : x ∈ space ℚ Unit (table S k r)) :
    represented S k r x := by
  induction h using Submodule.span_induction with
  | mem y z =>
    obtain ⟨C,m,rfl⟩ := z
    obtain ⟨b,t,rfl⟩ := List.mem_map.mp m
    refine ⟨Finsupp.lapply (b,[]),fun e v => ?_⟩
    exact (transpose ℚ Unit (sort_nodup S (· ≤ ·))
      (by rw [sort_toFinset]; exact entry_iff.mp v) t).symm
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | add y z _ _ f g =>
    obtain ⟨l,a⟩ := f
    obtain ⟨m,b⟩ := g
    exact ⟨l+m,fun i t => by rw [LinearMap.add_apply,a i t,b i t,Finsupp.add_apply]⟩
  | smul t x _ h =>
    obtain ⟨l,a⟩ := h
    exact ⟨t • l,fun i e => by rw [LinearMap.smul_apply,a i e,Finsupp.smul_apply]⟩

theorem negative (v : ∀ i ∈ S, 1 < i) (h : ¬ IsCoveringSet S) (t : k ≤ r) :
    ∃ w, paid S k r w 1 := by
  have a : Span.accepts (table S k r) [(0,1)] = true :=
    (Phase.at_least (Nat.pos_of_ne_zero (period_ne v)) (fun _ m => divides_period m) t).mpr
      (by rintro ⟨U,s,_,f⟩; exact h (extend_cover ((Grid.period_iff v s).mp f) v s))
  rw [accepts_iff ℚ Unit,parse,parse,add_zero,Rat.cast_one,one_smul] at a
  obtain ⟨l,b⟩ := represents a
  refine ⟨fun i => l (cell i []),fun e m => ?_⟩
  rw [←read_neighbors,b e m]
  by_cases y : e = 0 <;> simp [y,cell]

end
end Erdos1189.Indicator
