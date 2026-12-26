import FCBridge
import Lean.Util.CollectAxioms

/-! Inspect every local constant, including auxiliary declarations. This
auditor is not imported by the proof. -/
open Lean

def classify1189 : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "postulate"

/-- Equation lemmas can be generated independently in different branches.
Check exact identity, including binder names, as well as the mutual block. -/
def sameEquation1189 (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo s, .thmInfo t =>
    s.name == t.name && s.levelParams == t.levelParams && s.all == t.all &&
    Expr.equal s.type t.type && Expr.equal s.value t.value
  | _, _ => false

/-- Check the imported theorem's statement in the original environment.
The in-process cache of equation names is local to the generating module. -/
def equationOf1189 (n : Name) : Expr → Bool
  | .forallE _ _ b _ => equationOf1189 n b
  | .mdata _ b => equationOf1189 n b
  | e => e.isAppOfArity ``Eq 3 && e.getAppArgs[1]!.getAppFn.isConstOf n

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mut first : Std.HashMap Name (Name × ConstantInfo) := {}
  let mut count := 0
  let mut mods := 0
  let mut extra := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless (`Erdos1189).isPrefixOf mod || mod == `FCBridge do continue
    mods := mods + 1
    for c in md.constants do
      let n := c.name
      if c matches .axiomInfo _ then throwError "local postulate {n}"
      let tag ← if let some (origin,old) := first[n]? then do
          let some (.defnInfo _) := env.find? n.getPrefix | throwError "expected definition for {n}"
          unless origin != mod && n == (n.getPrefix ++ `eq_1) && equationOf1189 n.getPrefix c.type do
            throwError "unexpected shared declaration {n} in {origin} and {mod}"
          let some saved := env.find? n | throwError "missing shared declaration {n}"
          unless sameEquation1189 old c && sameEquation1189 c saved do
            throwError "nonidentical equation {n} in {origin} and {mod}"
          let .thmInfo info := c | throwError "expected theorem {n}"
          if sameEquation1189 old (.thmInfo {info with type := mkConst ``False}) ||
              sameEquation1189 old (.thmInfo {info with value := mkConst ``True.intro}) then
            throwError "accepted changed copy at {n}"
          pure "SHARED"
        else do
          pure "ENTRY"
      if tag == "ENTRY" then first := first.insert n (mod,c)
      let axs ← collectAxioms n
      for ax in axs do
        unless [``propext,``Classical.choice,``Quot.sound].contains ax do
          throwError "forbidden dependency {ax} in {n}"
      let aux := c.isUnsafe || c.isPartial
      if aux then extra := extra+1
      count := count + 1
      IO.println s!"{tag}\t{mod}\t{classify1189 c}\t{n}\t{if aux then "compiler" else "checked"}\t{axs}"
  if count == 0 then throwError "empty local declaration set"
  IO.println s!"INVENTORY OK modules={mods} declarations={first.size} occurrences={count} auxiliary={extra}"
