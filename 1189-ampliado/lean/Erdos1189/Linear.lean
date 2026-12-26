import Erdos1189.Assembly
import Erdos1189.Supply
import Erdos1189.Optimal

/-! The exact minimum and matching order of growth, with no
assumptions on the choice of residue classes after a deletion. -/

namespace Erdos1189
namespace Supply

def ratio : ℕ := 32^200 * 40000^2

theorem scales : ∃ K : ℕ, ∀ k ≥ K, ∃ n : ℕ,
    Rich n ∧ n^199 ≤ k ∧ 40000^2 * k ≤ n^200 ∧ n^200 ≤ ratio * k := by
  obtain ⟨s₀,hr⟩ := rich_powers
  let a := max s₀ ratio
  refine ⟨(32^a)^200 + 1, fun k hk => ?_⟩
  have hex : ∃ s : ℕ, 40000^2*k ≤ (32^s)^200 := by
    refine ⟨40000^2*k,?_⟩
    exact (Nat.le_succ _).trans ((exp_bound _).trans (Nat.le_self_pow (by decide) _))
  let s := Nat.find hex
  have upper : 40000^2*k ≤ (32^s)^200 := Nat.find_spec hex
  have large : a < s := by
    by_contra! h
    have := upper.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) h) 200)
    omega
  have hpos : 0 < s := (Nat.zero_le _).trans_lt large
  have prev : (32^(s-1))^200 < 40000^2*k := lt_of_not_ge
    (Nat.find_min hex (show s-1 < s by omega))
  have small : (32^s)^200 ≤ ratio*k := by
    calc
      _ = 32^200 * (32^(s-1))^200 := by
        rw [← mul_pow,← pow_succ',Nat.sub_add_cancel hpos]
      _ ≤ 32^200 * (40000^2*k) := Nat.mul_le_mul_left _ prev.le
      _ = _ := (mul_assoc ..).symm
  have rich := hr s ((le_max_left ..).trans large.le)
  refine ⟨32^s,rich,?_,upper,small⟩
  have le : ratio ≤ 32^s := (le_max_right s₀ ratio).trans
    (large.le.trans ((Nat.le_succ _).trans (exp_bound _)))
  apply le_of_mul_le_mul_left _ rich.positive
  exact (Nat.pow_succ' (m:=32^s) (n:=199)).symm.le.trans
    (small.trans (Nat.mul_le_mul_right k le))

theorem construction : ∃ C K : ℕ, ∀ k ≥ K, ∃ S, IsIrreducibleCoveringSet S ∧
    S.card = k ∧ ∀ m ∈ S, m ≤ C*k := by
  obtain ⟨K,h⟩ := scales
  refine ⟨9600*ratio,K,fun k hk => ?_⟩
  obtain ⟨n,hn,lo,hi,lim⟩ := h k hk
  obtain ⟨S,si,sc,_,sb⟩ := finite_construction hn lo hi
  refine ⟨S,si,sc,fun m hm => ?_⟩
  rw [mul_assoc]
  exact (sb m hm).trans (Nat.mul_le_mul_left _ lim)

end Supply

theorem minimum_linear : ∃ C : ℕ, ∀ k ≥ 5, ∃ n,
    Grid.minimum k = some n ∧ k+1 ≤ n ∧ n ≤ C*k := by
  obtain ⟨c,K,mk⟩ := Supply.construction
  refine ⟨max c (3*2^K),fun k hk => ?_⟩
  obtain ⟨n,hn,least⟩ := Grid.minimum_exact hk
  refine ⟨n,hn,Grid.size_lower least.1,?_⟩
  by_cases large : K ≤ k
  · obtain ⟨S,si,sc,sb⟩ := mk k large
    have hg := Finset.isGreatest_max' S si.1.nonempty
    exact (least.2 ⟨S,si,sc,hg⟩).trans
      ((sb _ hg.1).trans (Nat.mul_le_mul_right _ (le_max_left ..)))
  have top := sharp_maximum k hk
  have le := (least.2 top.1).trans
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : k-3 ≤ K)))
  exact (le.trans (le_max_right ..)).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem least_linear : ∃ C : ℕ, ∀ k ≥ 5, ∃ n, IsLeast (largestModulus k) n ∧
    k+1 ≤ n ∧ n ≤ C*k := by
  obtain ⟨C,h⟩ := minimum_linear
  refine ⟨C,fun k hk => ?_⟩
  obtain ⟨n,hn,lo,hi⟩ := h k hk
  exact ⟨n,Grid.minimum_sound hn,lo,hi⟩

end Erdos1189
