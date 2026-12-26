import Erdos1189.KcCan
import Erdos1189.KcAssemble

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

/-- Criticality of the one-marker selector. The assignment on any retained
submultiset can be replaced arbitrarily. No cardinality condition connects
the marker set with the number of types. -/
theorem Sound.critical {t : Dc.Data} {a : Selector} (ht : Sound t a) :
    Critical (a.plan t) :=
  ⟨ht.can,ht.needs⟩

end
end Erdos1189.Dense.Kc
