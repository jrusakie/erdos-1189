import Erdos1189.DaRoom

namespace Erdos1189.Dense
open Finset Filter Topology Dc
open scoped Classical
noncomputable section

def rigAt (n D b : ℕ) (V : Pattern) (F : ℕ → Scope) (l : ℕ) (f : ℕ → Scope)
    (m : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (G : Scope → ℕ) (A : Scope → ℕ → ℕ → ℕ) : Rig :=
  ⟨⟨n,D,b,V,F,l,f,reserved D B⟩,m,B,G,A⟩

variable {ε : ℝ} {D b n i : ℕ} {V : Pattern} {F : ℕ → ℕ → Scope} {v : Scope}

theorem CanGrow.tiny (u : CanGrow D F) (g : Targets ε D b V) :
    ∀ᶠ n in atTop, ∀ v ∈ pairs D V,
      ((∏ i ∈ v, ∑ p ∈ F n i, cap n D b v p : ℕ):ℝ)/(n:ℝ)^(600*D) < ε/8 := by
  apply (eventually_all_finset _).mpr
  intro v hv
  exact (type_cap_limit g.good g.bpos u.sub u.tm (mem_filter.mp hv).1).eventually
    (gt_mem_nhds (g.tiny _ hv))

theorem CanGrow.window (u : CanGrow D F) (g : Targets ε D b V) (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ l f m B G A, (rigAt n D b V (F n) l f m B G A).Window ε := by
  have total := caps_limit g.good g.bpos u.sub u.tm (Subset.refl V)
  have both := caps_limit g.good g.bpos u.sub u.tm (filter_subset _ _ : pairs D V ⊆ V)
  have cost := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((7+(V.card:ℝ)*2)/ε))
  filter_upwards [eventually_gt_atTop 0,total.eventually (lt_mem_nhds g.min),
    total.eventually (gt_mem_nhds g.max),both.eventually (lt_mem_nhds g.pairs),
    u.tiny g,u.room g,cost] with n hn lo hi bulk t w c
  have e : 0 < (n:ℝ)^(600*D) := by positivity
  intro l f m B G A
  refine ⟨?_,?_,?_,?_,w,?_⟩
  · rw [Layout.height,Nat.cast_pow]
    exact (lt_div_iff₀ e).mp lo |>.le
  · rw [Layout.height,Nat.cast_pow]
    exact (div_lt_iff₀ e).mp hi |>.le
  · have le := ((lt_div_iff₀ e).mp bulk).le
    rw [one_div,mul_comm,←div_eq_mul_inv] at le
    rw [Layout.height,Nat.cast_pow]
    exact le
  · intro v hv
    rw [Layout.height,Nat.cast_pow]
    exact ((div_lt_iff₀ e).mp (t v hv)).le
  · exact (div_le_iff₀' pos).mp c

end
end Erdos1189.Dense
