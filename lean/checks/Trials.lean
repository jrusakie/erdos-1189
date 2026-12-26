import Erdos1189.ProfilePair
import Erdos1189.GcAnswer
import Erdos1189.HiAnswer
import Erdos1189.IeAnswer
import Erdos1189.JfBound
import Erdos1189.LuAnswer
/-!
Executable regressions, required by the distribution check. None of these evaluations is imported
in an asserted mathematical result. In particular no native decision
procedure is added to the kernel.
-/
open Erdos1189 Erdos1189.Grid Erdos1189.Span Erdos1189.Sweep

namespace Regressions
def D : Mask := {2,3,4,6,12}
def S : Mask := {2,3,4,6,8,24}

def binary (T : List ℕ) : Index := T.foldr (fun i z => Erdos1189.Span.put i 1 z) 0
def van : Raw (FieldAt 6) := [(0,1),(binary [2,6],-1)]
def del : Raw (FieldAt 6) := [(0,1),(binary [8],-1),(binary [4,8],1),
  (binary [3],-1),(binary [3,8],1),(binary [3,4,8],-1)]

def probe (ok : Bool) (name : String) : IO Unit := do
  unless ok do throw (IO.userError ("failed " ++ name))
  IO.println ("OK " ++ name)

#eval show IO Unit from do
  let z := throughHeight 5 1 12
  probe (z.1 == {D} && z.2.length == 21) "affine"
  let y := (Cross.logAt 5 1 12).2.1
  probe (y == {{2,3,6},{2,4,6,12}}) "shallow triangular failure"
  probe (Global.execute 5 12 1 5 == (∅,some D)) "global minimum"
  probe (Global.execute 5 12 1 6 == ({D},none)) "global catalogue"
  probe (Profile.core 6 28 == insert 12 S && Profile.core 6 23 == D) "multiplicity"
  probe (Profile.clears 6 1 (Profile.properSize 6) (fun _ => ∅) S del) "fresh deletions"
  let pass := fun P => Profile.clears 6 1 (Row.free P) (Profile.recipient P) D van
  probe (pass {D} && !(pass ∅)) "short witness"
  probe ((Profile.inspect 5 12 1).2.1 == some D) "profile"
  probe (Fixed.Gc.minimum 4 == none && Fixed.Gc.run 5 == some D) "domain and first winner"
  let T : Mask := {2,3,4,6,8,12,24}
  probe (Fixed.Gc.test 6 T == (Fixed.probes T).erase (some 2)) "all independent flags"
  probe (Fixed.Gc.test 6 {2,6,8,12,24} == ∅) "two simultaneous deletions"
  probe (Fixed.Gc.run 6 == some (T.erase 3)) "executable minimum"
  probe (Sieved.kernel (T.erase 8) == D) "forced cascade"
  let cut := Sieved.forks 6 T {2,24} T
  probe (cut.card == 4 && cut.image Prod.snd == ({3,4,6,12} : Mask).image T.erase)
    "first absent partition"
  let L : Mask := {2,3,4,6,8,9,18,72}
  probe (Sieved.kernel L == L && Sieved.pivots 6 {8} {2} L == {8} &&
    Sieved.forks 6 {8} {2} L == ∅) "rejected child after preselection"
  probe (Sieved.search 6 == (some (T.erase 3),33)) "sieved minimum and charge"
  probe (Rapid.shortcut (7^6) T == some ((Fixed.probes T).erase (some 2)))
    "projected slots and fresh flags"
  probe (Rapid.search 8 == (some {2,3,6,8,9,18,24,36},219)) "rapid minimum before drop"
  probe (Rapid.search 9 == (some {2,3,4,5,10,12,15,20,30},95)) "rapid minimum after drop"
  probe (Sieved.Pruned.search 6 == ((some (T.erase 3),33),1)) "pruned initial failure"
  probe (Sieved.Pruned.search 8 == ((some {2,3,6,8,9,18,24,36},207),3)) "pruned before drop"
  probe (Sieved.Pruned.search 9 == ((some {2,3,4,5,10,12,15,20,30},89),2)) "pruned after drop"
  probe ((Sieved.Meter.gather (Finset.range 3) fun _ => ({none},2)).2 == 7) "repeated charges"
  probe (Sieved.Meter.search 5 == (((some D,17),0),423285)) "metered minimum"
end Regressions
