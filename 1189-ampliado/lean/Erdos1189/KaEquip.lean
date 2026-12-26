import Erdos1189.KaAllocate

namespace Erdos1189.Dense.Ka
open Finset Filter Dc Kc
open scoped Classical
noncomputable section

def excluded (D L Z : ℕ) (R : Scope) (B : ℕ → ℕ → ℕ) :=
  R ∪ reserved D B ∪ {L,Z}

def regLayout (n D : ℕ) (V : Pattern) (F : ℕ → Scope)
    (M R : Scope) (B : ℕ → ℕ → ℕ) (L Z : ℕ) : Layout :=
  ⟨n,D,D^3,V,F,1,fun _ => M,excluded D L Z R B⟩

variable {n D L Z : ℕ} {V : Pattern} {F : ℕ → Scope}
    {M R : Scope} {B : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {ε : ℝ}

theorem registers_eq : (regLayout n D V F M R B L Z).M = M := by
  simp [regLayout,Layout.M,markers]

theorem excluded_size (h : Km.Large D n) (u : Km.Supply n D (D^3) V F m ε)
    (z : Kl.Input D n V.card M R) (bb : BSupply n D B)
    (l : Rig.Bounds n L 4 5) (g : Rig.Bounds n Z 4 5) :
    ∀ p ∈ excluded D L Z R B, 4*D^3 * (excluded D L Z R B).card < p := by
  have cap : (excluded D L Z R B).card ≤ V.card + (600*D)^2 + 2 := by
    refine (card_union_le ..).trans (Nat.add_le_add ?_ card_le_two)
    exact (card_union_le ..).trans (Nat.add_le_add z.card.le (reserved_card ..))
  intro p hp
  have le : 4*D^3 * (excluded D L Z R B).card ≤ 8*D^3 * (V.card + (600*D)^2 + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) cap
  have s := le.trans_lt (h.wide u.few)
  have f : n ≤ n^4 := Nat.le_self_pow (by decide) _
  rcases mem_union.mp hp with x|x
  · rcases mem_union.mp x with y|y
    · exact le.trans_lt (z.large p y)
    · obtain ⟨i,hi,bi⟩ := mem_biUnion.mp y
      obtain ⟨j,hj,rfl⟩ := mem_image.mp bi
      exact s.trans_le ((Nat.le_self_pow (by decide : 2 ≠ 0) n).trans
        (bb.bounds _ (mem_range.mp hi) _ (mem_range.mp hj)).2.1.le)
  · rcases mem_insert.mp x with rfl|e
    · exact (s.trans_le f).trans l.2.1
    obtain rfl := mem_singleton.mp e
    exact (s.trans_le f).trans g.2.1

theorem admissible (h : Km.Large D n) (u : Km.Supply n D (D^3) V F m ε)
    (z : Kl.Input D n V.card M R) (bb : BSupply n D B)
    (l : Rig.Bounds n L 4 5) (g : Rig.Bounds n Z 4 5) :
    (regLayout n D V F M R B L Z).Admits := by
  have f : Layer n D V F := by
    refine ⟨h.nlarge,u.good,u.sub,?_⟩
    intro i hi
    rw [←card_pos,(u.grid _ hi).1]
    exact pow_pos (u.grid _ hi).2.1 _
  refine ⟨f,?_,(h.prep u.few).2.2.2,z.tags,excluded_size h u z bb l g,rfl,?_⟩
  · exact (show 2 ≤ D by have := h.ge; omega).trans (Nat.le_self_pow (by decide) _)
  · rw [registers_eq]; exact z.primes

end
end Erdos1189.Dense.Ka
