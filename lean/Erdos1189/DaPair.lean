import Erdos1189.DaSound
import Erdos1189.DaPay

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

variable {n a b c e p q u v k : ℕ} {M S T : Scope}

def Site (n a p : ℕ) := p.Prime ∧ n < p ∧ p ≤ n^a

theorem Rig.Bounds.site (h : Rig.Bounds n p b a) (l : 0 < b) :
    Site n a p :=
  ⟨h.1,(Nat.le_self_pow l.ne' _).trans_lt h.2.1,h.2.2⟩

theorem pair_anchor (h : S ∈ block {p,q} k) :
    S.card ≤ 2 ∧ p ∈ S ∧ q ∈ S := by
  obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp h
  exact ⟨card_le_two,by simp,by simp⟩

theorem pair_volume (hp : 0 < p) : volume {p,q} ≤ p*q := by
  by_cases e : p = q
  · subst q
    simpa [volume] using Nat.le_mul_of_pos_left p hp
  · simp [volume,e]

theorem Pay.pair (hp : Site n a p) (hq : Site n b q) (hk : k ≤ n^c) :
    Pay n M c (a+b+c) (block {p,q} k) := by
  apply Pay.line _ hk
  · exact (Nat.mul_le_mul (pair_volume hp.1.pos) hk).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hp.2.2 hq.2.2)).trans (by rw [pow_add,pow_add]))
  · refine ⟨⟨by simp,?_⟩,Or.inl card_le_two⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|e
    · exact ⟨hp.1,Or.inl hp.2.1⟩
    · obtain rfl := mem_singleton.mp e
      exact ⟨hq.1,Or.inl hq.2.1⟩

theorem Pay.mixed (hp : Site n a p) (hq : Site n b q) (hk : k ≤ n^c)
    (low : q*k ≤ n^e) : Pay n M c (a+e) (block {p,q} k) := by
  apply Pay.line _ hk
  · refine (Nat.mul_le_mul_right _ (pair_volume (q:=q) hp.1.pos)).trans ?_
    rw [mul_assoc,pow_add]
    exact Nat.mul_le_mul hp.2.2 low
  · refine ⟨⟨by simp,?_⟩,Or.inl card_le_two⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|e
    · exact ⟨hp.1,Or.inl hp.2.1⟩
    · obtain rfl := mem_singleton.mp e
      exact ⟨hq.1,Or.inl hq.2.1⟩

end
end Erdos1189.Dense
