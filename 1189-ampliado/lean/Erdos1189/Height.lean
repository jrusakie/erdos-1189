import Erdos1189.Joint

/-! Erdős also asked for the maximum reciprocal sum under a bound on
the moduli. Here the number of moduli is allowed to vary. -/
namespace Erdos1189
open Finset Filter Asymptotics
noncomputable section

def atHeight (x : ℕ) := {s : ℝ | ∃ S, IsIrreducibleCoveringSet S ∧
  (∀ d ∈ S, d ≤ x) ∧ s = reciprocals S}

def heightReciprocal (x : ℕ) := sSup (atHeight x)

theorem height_greatest (x : ℕ) (h : (atHeight x).Nonempty) :
    IsGreatest (atHeight x) (heightReciprocal x) := by
  classical
  let R := (Icc 2 x).powerset.filter IsIrreducibleCoveringSet
  have inside {S : Finset ℕ} (a : IsIrreducibleCoveringSet S) (b : ∀ d ∈ S, d ≤ x) :
      S ∈ R := mem_filter.mpr ⟨mem_powerset.mpr (fun d e =>
        mem_Icc.mpr ⟨a.1.1 d e,b d e⟩),a⟩
  obtain ⟨_,S,hs,hb,_⟩ := h
  obtain ⟨T,ht,mx⟩ := exists_max_image R reciprocals ⟨S,inside hs hb⟩
  obtain ⟨p,c⟩ := mem_filter.mp ht
  have g : IsGreatest (atHeight x) (reciprocals T) := by
    refine ⟨⟨T,c,fun d e => (mem_Icc.mp (mem_powerset.mp p e)).2,rfl⟩,?_⟩
    rintro _ ⟨U,u,b,rfl⟩
    exact mx _ (inside u b)
  rw [heightReciprocal,g.csSup_eq]
  exact g

theorem height_bounds : ∀ᶠ x : ℕ in atTop,
    IsGreatest (atHeight x) (heightReciprocal x) ∧
    Real.log x ≤ 3840000 * heightReciprocal x ∧ heightReciprocal x ≤ 1 + Real.log x := by
  obtain ⟨C,K,h⟩ := Supply.joint
  filter_upwards [eventually_ge_atTop ((C+K+2)^2)] with x hx
  let k := Nat.sqrt x
  have lo : C+K+2 ≤ k := Nat.le_sqrt.mpr (by rwa [← sq])
  obtain ⟨S,hs,_,b,r⟩ := h k (by omega)
  have lim : C*k ≤ x := (Nat.mul_le_mul_right _ (by omega : C ≤ k)).trans (Nat.sqrt_le _)
  have mem : reciprocals S ∈ atHeight x := ⟨S,hs,fun d e => (b d e).trans lim,rfl⟩
  have g := height_greatest x ⟨_,mem⟩
  refine ⟨g,?_,?_⟩
  · have hl : x ≤ k^4 := by
      have small : x < (k+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
      have bound : k+1 ≤ k^2 := by nlinarith [show 2 ≤ k by omega]
      exact small.le.trans ((Nat.pow_le_pow_left bound 2).trans (by rw [←pow_mul]))
    have pos : 0 < x := (pow_pos (Nat.succ_pos _) _).trans_le hx
    have comp := Real.log_le_log (show (0:ℝ) < x by exact_mod_cast pos)
      (show (x : ℝ) ≤ (k:ℝ)^4 by exact_mod_cast hl)
    rw [Real.log_pow] at comp
    norm_num at comp
    linarith only [comp,r,g.2 mem]
  · obtain ⟨U,hu,bnd,eq⟩ := g.1
    rw [eq]
    exact (reciprocals_mono (show U ⊆ Icc 1 x from fun d e =>
      mem_Icc.mpr ⟨(hu.1.1 _ e).le,bnd _ e⟩)).trans
        ((harmonic_real x).symm.le.trans (harmonic_le_one_add_log x))

end
end Erdos1189
