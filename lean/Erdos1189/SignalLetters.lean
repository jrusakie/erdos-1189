import Erdos1189.SignalRealize
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register

/-! Encode a whole family of permissions and exponent words at once. -/

abbrev Device := Machine ℚ (ℕ × ℕ)
abbrev Readout := Machine ℚ ℕ

def bits (S : Mask) (i : ℕ) := if i ∈ S then 1 else 0

def letter (S : Mask) (e : Index) (i : ℕ) := (bits S i,e i)

def value (M : Device) (u : List ℕ) (S : Mask) (e : Index) := score M u (letter S e)

def test (u : List ℕ) (r : ℕ) (M : Device) :=
  ∃ C, checks M (fun _ => range 2 ×ˢ range (r+1)) C u

def inspect (u : List ℕ) (M : Readout) :=
  ∃ C, checks M (fun _ => range 2) C u

theorem bit_one : bits S i = 1 ↔ i ∈ S := by simp [bits]

theorem bit_two (S : Mask) (i : ℕ) : bits S i ∈ range 2 := by
  simp only [bits,mem_range]
  split <;> decide

theorem assign {a : ℕ → ℕ} (h : ∀ i ∈ u, a i ∈ range 2) :
    ∃ S ⊆ u.toFinset, ∀ i ∈ u, bits S i = a i := by
  refine ⟨_,filter_subset (fun i => a i = 1) u.toFinset,fun i m => ?_⟩
  have v := mem_range.mp (h i m)
  simp only [bits,mem_filter,List.mem_toFinset.mpr m,true_and]
  split <;> omega

theorem bits_inj (s : S ⊆ u.toFinset) (t : T ⊆ u.toFinset)
    (b : ∀ i ∈ u, bits S i = bits T i) : S = T := by
  ext i
  constructor
  · intro j
    exact bit_one.mp ((b i (List.mem_toFinset.mp (s j))).symm.trans (bit_one.mpr j))
  intro j
  exact bit_one.mp ((b i (List.mem_toFinset.mp (t j))).trans (bit_one.mpr j))

theorem pair_test (d : u.Nodup) (r : ℕ) (M : Device) :
    test u r M ↔ ∀ S ⊆ u.toFinset, ∀ e ∈ boxAt u r, value M u S e = 0 := by
  rw [test,Register.test_iff _ _ d]
  constructor
  · intro h S _ e b
    exact h _ (fun i _ => mem_product.mpr ⟨bit_two S i,
      mem_range.mpr (Nat.lt_succ_of_le (((mem_boxAt d).mp b).2 i))⟩)
  intro h a v
  obtain ⟨S,m,c⟩ := assign (a:=fun i => (a i).1) (u:=u)
    (fun i b => (mem_product.mp (v i b)).1)
  have f : localize u (fun i => (a i).2) ∈ boxAt u r :=
    localize_mem d (fun i b => (mem_product.mp (v i b)).2)
  rw [←h S m _ f]
  exact score_ext M (fun i b => Prod.ext (c i b).symm (localize_at (fun i => (a i).2) b).symm)

theorem single_test (d : u.Nodup) (M : Readout) :
    inspect u M ↔ ∀ S ⊆ u.toFinset, score M u (bits S) = 0 := by
  rw [inspect,Register.test_iff _ _ d]
  constructor
  · exact fun h S _ => h _ (fun i _ => bit_two S i)
  intro h a v
  obtain ⟨S,m,c⟩ := assign v
  exact (score_ext M c).symm.trans (h S m)

end
end Erdos1189.Indicator
