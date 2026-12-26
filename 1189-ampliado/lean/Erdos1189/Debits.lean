import Erdos1189.RoughRows
/-! Separate counts for ordinary and exceptional charges. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Incidence
open Real
variable {N k n m i j r s B C h p : ℕ} {a b d : ℝ} {A H : Finset ℕ}
    {L : List (Place N)} {P Q Y : ℕ → Finset ℕ}
local instance (priority := high) (N : ℕ) : DecidableEq (Place N) := Classical.typeDecidableEq _

def paidSlots (Y D : ℕ → Finset ℕ) (i : ℕ) := (Y i).filter fun m => m ∉ D i

def singlesTax (k : ℕ) (L : List (Place N)) (Y : ℕ → Finset ℕ) :=
  paidSlots Y (plain k (columns L))
def tailsTax (k : ℕ) (L : List (Place N)) (H : Finset ℕ) (a : ℝ) (Y : ℕ → Finset ℕ) :=
  paidSlots Y (fun i => ordinary k (columns L) H i a)

theorem taxes_le (k : ℕ) (L : List (Place N)) (H : Finset ℕ) (a b : ℝ)
    (w : 0 ≤ b) (Y : ℕ → Finset ℕ) :
    ∑ i ∈ range L.length, charges k (columns L) H a b i (Y i) ≤
    total (singlesTax k L Y) L.length * a + total (tailsTax k L H a Y) L.length * b := by
  simp only [total,Nat.cast_sum,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [singlesTax,tailsTax,paidSlots,paidSlots,←nsmul_eq_mul,←nsmul_eq_mul,←sum_const,←sum_const,
    sum_filter,sum_filter,←sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  unfold rowTax suppTax
  split_ifs <;> first | contradiction | linarith

variable (R : Reading k r B C h A L P Q Y)
include R

theorem Reading.size_slots (v : i < L.length) :
    (Y i).card = fee (visits (columns L) i) :=
  (R.alloc i v).2.2.1.trans (R.slots v)

theorem Reading.singles_tax (v : i < L.length) (e : C < columns L i) :
    (singlesTax k L Y i).card ≤ (missed L P Y i).card := by
  refine card_le_card fun m u => ?_
  obtain ⟨x,g⟩ := mem_filter.mp u
  exact missed_mem.mpr ⟨x,fun z => g (R.plain_slot v e z)⟩

theorem Reading.tails_tax (v : i < L.length)
    (e : Eligible k H (visits (columns L) i) a) :
    (tailsTax k L H a Y i).card ≤ (rough L H Y i).card := by
  refine card_le_card fun m u => ?_
  obtain ⟨x,g⟩ := mem_filter.mp u
  refine rough_mem.mpr ⟨x,fun q => g ?_⟩
  change m ∈ ordinary k (columns L) H i a
  simp only [ordinary,ite_eq_left e]
  have z := joint_mem ((R.route.prefix v.le).bases_mem (before_sub L i m)) q
  rw [remnant,R.read v.le (R.placed v x)] at z
  exact z

theorem Reading.menus_mem (w : 1 ≤ r) (v : i < L.length) (a : ℝ) (H : Finset ℕ) :
    Y i ∈ menus k r (columns L) H a i :=
  mem_powersetCard.mpr ⟨fun _ u => mem_union_right _ (R.fallback v u w), R.size_slots v⟩

theorem Reading.encode (w : 1 ≤ r) {u : ℝ} (g :
    ∑ i ∈ range L.length, charges k (columns L) H a b i (Y i) ≤ u) :
    Covered k r (columns L) H a b L.length u A := by
  refine ⟨Y,_,R.last,fun _ v => R.menus_mem w v a H,?_,g⟩
  have t : (range L.length).biUnion Y = prior Y L.length := by
    ext x
    rw [mem_biUnion,mem_prior]
    simp
  rw [t,sdiff_union_of_subset R.prior_sub]

end
end Erdos1189.Refined
