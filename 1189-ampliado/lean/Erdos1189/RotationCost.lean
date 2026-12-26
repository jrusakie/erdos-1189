import Erdos1189.RotationMask
import Erdos1189.PivotWord
import Erdos1189.PivotPacked
namespace Erdos1189.Rotation
open Finset Erdos1189.Register Erdos1189.Grid
open Erdos1189.Orbit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A : Finset ℕ} {a z g : ℕ → ℕ}
    {F : Machine K ℕ → Machine K ℕ} {M N : Machine K ℕ}
open Erdos1189.Transport Erdos1189.Transport.Direct
open Erdos1189.Indicator

/-! Optimize the height by taking maxima on the selected sites,
or the mass by adding the negative reciprocal prices. -/

def two (_ : ℕ) := range 2

def chosen (u : List ℕ) (a : ℕ → ℕ) := u.toFinset.filter (fun i => a i = 1)

def bill (w : ℕ → ℚ → ℚ) : Pivot.Price two
  | [],_ => 0
  | i::u,b =>
    let t : ↥(two i) × Hankel.Letters two u := b
    if t.1.val = 1 then w i (bill w u t.2) else bill w u t.2

structure tracks (w : ℕ → ℚ → ℚ) (cost : Finset ℕ → ℚ) : Prop where
  empty : cost ∅ = 0
  add : ∀ i S, i ∉ S → cost (insert i S) = w i (cost S)
  mono : ∀ i, Monotone (w i)

variable {rate : ℕ → ℚ → ℚ} {cost : Finset ℕ → ℚ}

theorem order (t : tracks rate cost) : Pivot.ordered (bill rate) := by
  intro u i b a z q
  simp only [bill,Hankel.join]
  by_cases h : b.val = 1
  · simpa only [h,↓reduceIte] using t.mono i q
  simpa only [h,↓reduceIte] using q

theorem charges (t : tracks rate cost) (d : u.Nodup) (h : accepts two u a) :
    bill rate u (Hankel.word two a u h) = cost (chosen u a) := by
  induction u with
  | nil => simp [bill,chosen,t.empty]
  | cons i u ih =>
    obtain ⟨y,d⟩ := List.nodup_cons.mp d
    have q : accepts two u a := fun _ m => h _ (List.mem_cons_of_mem _ m)
    have m : i ∉ chosen u a := fun r => y (List.mem_toFinset.mp (mem_filter.mp r).1)
    have e : chosen (i::u) a = if a i = 1 then insert i (chosen u a) else chosen u a := by
      simp only [chosen,List.toFinset_cons,filter_insert]
    simp only [Hankel.word,bill,Hankel.join,ih d q,e]
    split <;> simp [t.add _ _ m]

def tall (i : ℕ) (t : ℚ) := max (i : ℚ) t

def rich (i : ℕ) (t : ℚ) := t - (i : ℚ)⁻¹

theorem heights : tracks tall (fun S => (Direct.height S : ℚ)) := by
  refine ⟨by simp [Direct.height],?_,fun _ _ _ l => max_le_max le_rfl l⟩
  intro i S _
  simp [Direct.height,tall,sup_insert,Nat.cast_max]

theorem sums : tracks rich (fun S => -rationalMass S) := by
  refine ⟨by simp [rationalMass],?_,fun _ _ _ l => sub_le_sub l le_rfl⟩
  intro i S t
  simp only [rationalMass,sum_insert t,rich]
  ring

theorem chosen_bits (s : S ⊆ u.toFinset) : chosen u (Indicator.bits S) = S := by
  ext i
  simp only [chosen,mem_filter,bit_one]
  exact ⟨fun h => h.2,fun b => ⟨s b,b⟩⟩

theorem as_bits (h : accepts two u a) :
    ∀ i ∈ u, Indicator.bits (chosen u a) i = a i := by
  intro i m
  have t := mem_range.mp (h i m)
  simp only [chosen,Indicator.bits,mem_filter,List.mem_toFinset.mpr m,true_and]
  split <;> omega

end
end Erdos1189.Rotation
