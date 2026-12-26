import Erdos1189.DaFactor

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

variable {D n i p : ℕ} {V : Pattern} {v : Scope}

def rank (v : Scope) : ℕ := if h : v.Nonempty then v.min' h else 0
def residual (D : ℕ) (v : Scope) := 600*D - ∑ j ∈ v, j
def splitExp (D : ℕ) (v : Scope) (i : ℕ) : ℕ :=
  if v.card = 2 then 300*D
  else i+2 + if i = rank v then residual D v - 2*v.card else 0

def idx (n p : ℕ) := if h : ∃ i, p ∈ band n i then h.choose else 0

theorem band_index (hn : 2 ≤ n) (hp : p ∈ band n i) : idx n p = i := by
  have E : ∃ i, p ∈ band n i := ⟨i,hp⟩
  have a : p ∈ band n (idx n p) := by simpa [idx,E] using E.choose_spec
  obtain ⟨⟨b,c⟩,_⟩ := mem_band.mp a
  obtain ⟨⟨d,e⟩,_⟩ := mem_band.mp hp
  by_contra ne
  rcases Ne.lt_or_gt ne with l|l
  · exact d.not_ge (c.trans (Nat.pow_le_pow_right (by omega) l))
  · exact b.not_ge (e.trans (Nat.pow_le_pow_right (by omega) l))

namespace Good
variable (h : Good D V) (hv : v ∈ V)
include h hv

theorem rank_mem : rank v ∈ v := by
  have e := h.nonempty hv
  simpa [rank,e] using min'_mem v e

theorem rank_le (hi : i ∈ v) : rank v ≤ i := by
  have e := h.nonempty hv
  simpa [rank,e] using min'_le v i hi

theorem residual_bounds : (∑ i ∈ v, i) + Dense.residual D v = 600*D ∧
    3*v.card+100 ≤ Dense.residual D v ∧ Dense.residual D v+100 ≤ rank v ∧
    Dense.residual D v+100 ≤ 200*D := by
  have := h.residual v hv
  have := h.stop v hv _ (h.rank_mem hv)
  have := h.small v hv
  unfold Dense.residual
  omega

theorem split_sum : (∑ i ∈ v, splitExp D v i) = 600*D := by
  obtain ⟨e,hl,_⟩ := h.residual_bounds hv
  by_cases two : v.card = 2
  · simp [splitExp,two]
    omega
  · simp only [splitExp,two,↓reduceIte,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,
      sum_ite_eq',h.rank_mem hv]
    omega

theorem split_bounds (hi : i ∈ v) :
    i+2 ≤ splitExp D v i ∧ splitExp D v i+50 ≤ 2*i ∧
    (200*D < i → splitExp D v i ≤ 300*D) := by
  have := h.separated v hv i hi
  obtain ⟨e,hl,hk,_⟩ := h.residual_bounds hv
  have := h.rank_le hv hi
  have := h.length v hv
  unfold splitExp
  split
  next two =>
    obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
    have := h.separated v hv a (by simp [eq])
    have := h.separated v hv b (by simp [eq])
    have := h.stop v hv i hi
    have io : i = a ∨ i = b := by simpa [eq] using hi
    rw [eq,sum_pair ne] at *
    rcases io with rfl|rfl <;> omega
  next three =>
    split
    next eq =>
      have : ¬ 200*D < i := by
        intro lt
        have only (j : ℕ) (hj : j ∈ v) :=
          le_antisymm (h.lone v hv (by omega) _ hi lt j hj) (eq.symm ▸ h.rank_le hv hj : i ≤ j)
        have ss : v ⊆ {i} := fun j e => mem_singleton.mpr (only j e)
        have := card_le_card ss
        simp only [card_singleton] at this
        omega
      omega
    next ne => omega

end Good

end
end Erdos1189.Dense
