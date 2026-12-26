import Erdos1189.DaLimits
import Erdos1189.DlAux
import Erdos1189.DlFinish

namespace Erdos1189.Dense
open Finset Filter Topology Dc
open scoped Classical
noncomputable section

variable {ε : ℝ} {D b n i : ℕ} {V : Pattern} {F : ℕ → ℕ → Scope} {v : Scope}

theorem BSupply.reserves {B : ℕ → ℕ → ℕ} (h : BSupply n D B) :
    ∀ p ∈ reserved D B, n < p := by
  intro p hp
  obtain ⟨i,hi,a⟩ := mem_biUnion.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp a
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt
    (h.bounds i (mem_range.mp hi) j (mem_range.mp hj)).2.1

theorem CanGrow.equip (u : CanGrow D F) (g : Targets ε D b V)
    {l : ℕ} {f : ℕ → Scope} (mk : Markers l f) (hl : 1 ≤ l) (many : V.card < 2^l)
    {m : ℕ → ℕ → ℕ}
    (event : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, 0 < i → i+1 ≤ 300*D →
      (F n i).card = m n i ^ (600*D) ∧ 0 < m n i ∧ m n i ≤ n) :
    ∀ᶠ n in atTop, (∀ p ∈ markers l f, Nat.Prime p ∧ p ≤ n) →
      supplyTags l f n b → ∃ B G A, (rigAt n D b V (F n) l f (m n) B G A).Ready := by
  filter_upwards [supplyB D,supplyGA g.good.large V,event,u.mean g.good,
    eventually_ge_atTop (4*b*(600*D)^2),eventually_ge_atTop b,
    eventually_ge_atTop (600*D+V.card+100),eventually_ge_atTop (2^l),
    eventually_ge_atTop (volume (markers l f)),eventually_ge_atTop (V.card*(50*(600*D))^(600*D))]
    with n hb ha grid avg cost bs num power size fee
  intro fixed tag
  obtain ⟨B,hB⟩ := hb
  obtain ⟨G,A,hG⟩ := ha
  have hn := g.bpos.trans bs
  have shape (i : ℕ) (hi : i ∈ V.biUnion id) :
      (F n i).card = m n i ^ (600*D) ∧ 0 < m n i ∧ m n i ≤ n := by
    obtain ⟨a,y,_⟩ := g.good.range hi
    exact grid i (by omega) (by omega)
  have covers : Layer n D V (F n) := by
    refine ⟨hn,g.good,u.sub n,?_⟩
    intro i hi
    rw [←card_pos,(shape i hi).1]
    exact pow_pos (shape i hi).2.1 _
  have tagged : Tagged n b l f (reserved D B) :=
    ⟨tag,hB.reserves,(Nat.mul_le_mul_left _ (reserved_card D B)).trans cost⟩
  exact ⟨B,G,A,⟨⟨covers,g.bpos,bs,tagged,mk,many,hl,fixed⟩,shape,hB,hG,rfl,
    num,⟨power,size⟩,avg,fee⟩⟩

end
end Erdos1189.Dense
