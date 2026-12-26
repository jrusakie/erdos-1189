import Erdos1189.DcCan
import Erdos1189.DcNeeds

/-! Criticality of the dense prime-prefix product, with fresh marks
allowed on any retained copies of the original stock. -/
namespace Erdos1189.Dense.Dc

theorem Data.Sound.critical {t : Data} (h : t.Sound) : Critical t.plan :=
  ⟨h.can, h.needs⟩

end Erdos1189.Dense.Dc
