import Erdos1189.MomentLimit
/-! All prime-depth items at or above the price, including equality. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
def tray (d : ℝ) (t : ℕ) := (band (d*tauTerm t)).image (fun p => (p,t))
def basket (d : ℝ) := (range ⌊d⌋₊).biUnion (tray d)

theorem tray_mem {z : Item} : z ∈ tray d t ↔ z.2 = t ∧ z.1 ∈ band (d*tauTerm t) := by
  obtain ⟨p,j⟩ := z
  simp only [tray,mem_image,Prod.mk.injEq]
  exact ⟨by rintro ⟨_,u,rfl,rfl⟩; exact ⟨rfl,u⟩,fun h => ⟨_,h.2,rfl,h.1.symm⟩⟩

theorem tray_bound {z : Item} (h : 0 ≤ d) (m : z ∈ tray d t) : t < ⌊d⌋₊ := by
  obtain ⟨e,g⟩ := tray_mem.mp m
  subst t
  obtain ⟨p,y⟩ := (mem_band (mul_nonneg h (tauTerm_pos _).le)).mp g
  have v := unit_budget (i:=z) y h
  have b := (le_mul_of_one_le_left (by positivity : 0 ≤ (z.2:ℝ)+1) (unit_min (z:=z) p)).trans v
  exact Nat.le_floor (by simpa using b)

theorem basket_mem {z : Item} (v : 0 < d) :
    z ∈ basket d ↔ z.1.Prime ∧ 1/d ≤ speed z := by
  have a : z ∈ basket d ↔ z ∈ tray d z.2 := by
    refine ⟨fun m => ?_,fun m => mem_biUnion.mpr ⟨_,mem_range.mpr (tray_bound v.le m),m⟩⟩
    obtain ⟨t,_,e⟩ := mem_biUnion.mp m
    rw [(tray_mem.mp e).1]
    exact e
  rw [a,tray_mem,and_iff_right rfl,mem_band (mul_pos v (tauTerm_pos _)).le]
  exact and_congr_right fun h => (high_exp h v).symm

theorem basket_mono (v : 0 < a) (l : a ≤ b) : basket a ⊆ basket b := by
  intro i m
  obtain ⟨g,f⟩ := (basket_mem v).mp m
  exact (basket_mem (v.trans_le l)).mpr ⟨g,(one_div_le_one_div_of_le v l).trans f⟩

theorem tray_sum (d : ℝ) (t : ℕ) (g : Item → ℝ) :
    ∑ i ∈ tray d t, g i = ∑ p ∈ band (d*tauTerm t), g (p,t) :=
  sum_image (fun _ _ _ _ e => congrArg Prod.fst e)

theorem layer_sum (h : 0 ≤ d) (g : Item → ℝ) :
    ∑ i ∈ basket d, g i = ∑' t, ∑ p ∈ band (d*tauTerm t), g (p,t) := by
  have s : Set.PairwiseDisjoint (↑(range ⌊d⌋₊)) (tray d) := by
    intro i _ j _ e
    exact disjoint_left.mpr fun _ m n => e ((tray_mem.mp m).1.symm.trans (tray_mem.mp n).1)
  rw [basket,sum_biUnion s,tsum_eq_sum (s:=range ⌊d⌋₊)]
  · exact sum_congr rfl fun t _ => tray_sum d t g
  · intro t n
    rw [←tray_sum]
    exact sum_eq_zero fun _ m => (n (mem_range.mpr (tray_bound h m))).elim

end
end Erdos1189.Refined
