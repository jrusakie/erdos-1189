import Erdos1189.KlLower
import Erdos1189.KlReserve
import Erdos1189.KlWindow

/-! Uniform arithmetic inputs, independently of any layout. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Real
open scoped Classical
noncomputable section

variable {S T M R : Scope} {n t p q H D s : ℕ}

theorem inputs : Contract := by
  filter_upwards [distinguished,tags_supply,reserve_supply,lower_supply,
    eventually_ge_atTop 10] with D special tags reserve lower dp
  intro n hn s _ hs
  obtain ⟨R,card,z,large,small⟩ := special s hs
  let M := R ∪ both D
  have pos : 0 < D := by omega
  have zone : Zone D M := by
    intro p hp
    rcases mem_union.mp hp with a|b
    · exact z p a
    obtain ⟨pr,l,u⟩ := both_spec pos p b
    exact ⟨pr,(Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right pos (by decide : 2 ≤ 3))).trans_lt l,u⟩
  refine ⟨M,R,subset_union_left,card,?_,large,?_,tags n hn M zone subset_union_right,
    reserve n hn M zone,lower n hn M zone⟩
  · intro p hp
    exact ⟨(zone p hp).1,(zone p hp).2.2.trans (window_ceiling dp hn)⟩
  intro q hq
  obtain ⟨h,no⟩ := mem_sdiff.mp hq
  exact small.trans_lt (both_spec pos q ((mem_union.mp h).resolve_left no)).2.1

end
end Erdos1189.Dense.Kl
