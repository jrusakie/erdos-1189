import FCBridge
import Lean.Replay

/-! Local adaptation of the empty-environment audit built for Erdős 1167.
Not a mathematical import. Direct labelled references are collected before
the empty-environment replay. The exports to other kernels are separate. -/
open Lean
namespace ProofAudit1189

def required : List Name := [
  ``Pinned1189.erdos_1189.parts.i, ``Pinned1189.erdos_1189.parts.ii,
  ``Pinned1189.erdos_1189.parts.iii, ``Pinned1189.erdos_1189.parts.iv,
  ``Erdos1189.minimum_theta, ``Erdos1189.Transport.accept_value,
  ``Erdos1189.Transport.strategies, ``Erdos1189.Grid.Scalar.scalar_comparison]

def kind : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "postulate"

abbrev Edges := Array (String × Name)

def direct (tag : String) (e : Expr) : Edges := Id.run do
  let mut refs := e.getUsedConstants.map (tag, ·)
  if (e.find? fun | .lit (.natVal _) => true | _ => false).isSome then
    refs := refs ++ #[``Nat, ``Nat.zero, ``Nat.succ].map ("nat-literal", ·)
  if (e.find? fun | .lit (.strVal _) => true | _ => false).isSome then
    refs := refs ++ #[``String, ``String.ofList, ``Char.ofNat, ``List.cons, ``List.nil].map ("str-literal", ·)
  return refs

def edges (c : ConstantInfo) : Edges := Id.run do
  let mut out := direct "type" c.type
  if let some v := c.value? (allowOpaque := true) then out := out ++ direct "value" v
  match c with
  | .inductInfo i =>
    out := out ++ i.ctors.toArray.map ("constructor", ·) ++ i.all.toArray.map ("group", ·)
    out := out.push ("recursor",mkRecName i.name)
  | .ctorInfo i => out := out.push ("inductive",i.induct)
  | .recInfo i =>
    out := out ++ i.all.toArray.map ("group", ·)
    for r in i.rules do
      out := out.push ("rule-constructor",r.ctor) ++ direct "rule" r.rhs
  | .quotInfo _ =>
    out := out ++ #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Eq].map ("quotient", ·)
  | _ => pure ()
  return out

def allowed : List Name := [``propext,``Classical.choice,``Quot.sound]

def controls (env : Kernel.Environment) : IO Unit := do
  let n := ``Pinned1189.erdos_1189.parts.ii
  let some (.thmInfo t) := env.find? n | throw <| IO.userError s!"missing control {n}"
  let name := n ++ `testCopy
  let copy := { t with name := name, all := [name] }
  match env.addDeclCore 0 0 (.thmDecl copy) (cancelTk? := none) with
  | .error _ => throw <| IO.userError "the valid copy failed"
  | .ok _ => IO.println s!"VALID {n}"
  match env.addDeclCore 0 0 (.thmDecl {copy with type := .const ``False []}) (cancelTk? := none) with
  | .error (.declTypeMismatch ..) => IO.println s!"REJECTED {n} declTypeMismatch"
  | _ => throw <| IO.userError "type control did not fail as expected"
  let .lam x a (.lam y b (.app g (.bvar 0)) bj) bi := t.value
    | throw <| IO.userError "unexpected proof shape"
  let bad := Expr.lam x a (.lam y b (.app g (.bvar 1)) bj) bi
  match env.addDeclCore 0 0 (.thmDecl {copy with value := bad}) (cancelTk? := none) with
  | .error (.appTypeMismatch ..) => IO.println s!"REJECTED {n} appTypeMismatch"
  | _ => throw <| IO.userError "proof control did not fail as expected"

def audit (dir : System.FilePath) : CoreM Unit := do
  let env ← getEnv
  let inp ← IO.FS.readFile "checks/roots.tsv"
  let mut roots := []
  let mut index : NameSet := {}
  for s in inp.splitOn "\n" do
    if s.trimAscii.isEmpty then continue
    let [k,q,m] := s.splitOn "\t" | throwError "bad root line"
    let n := q.toName
    if index.contains n then throwError "duplicate root {n}"
    let some c := env.find? n | throwError "missing root {n}"
    unless k == kind c do throwError "unexpected kind for {n}"
    let some i := env.getModuleIdxFor? n | throwError "root module missing {n}"
    unless m == toString env.header.moduleNames[i]! do throwError "unexpected module for {n}"
    roots := n :: roots
    index := index.insert n
  for n in required do
    unless index.contains n do throwError "MISSING REQUIRED ROOT {n}"
  let nodes ← IO.FS.Handle.mk (dir / "nodes.tsv") .write
  let arcs ← IO.FS.Handle.mk (dir / "edges.tsv") .write
  nodes.putStrLn "name\tmodule\tkind\tlevels"
  arcs.putStrLn "from\trole\tto"
  let mut todo := roots
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some c := env.find? n | throwError "missing dependency {n}"
    if c.isUnsafe || c.isPartial then throwError "untrusted definition {n}"
    if c matches .axiomInfo _ then
      unless allowed.contains n do throwError "unapproved postulate {n}"
      axioms := axioms.push n
    if ["Lean.ofReduceBool","Lean.ofReduceNat","Lean.reduceBool","Lean.reduceNat","sorryAx"].contains n.toString then
      throwError "forbidden dependency {n}"
    let some idx := env.getModuleIdxFor? n | throwError "missing module of {n}"
    let moduleName := env.header.moduleNames[idx]!
    nodes.putStrLn s!"{n}\t{moduleName}\t{kind c}\t{c.levelParams.length}"
    seen := seen.insert n c
    for (role,m) in edges c do
      arcs.putStrLn s!"{n}\t{role}\t{m}"
      count := count + 1
      todo := m :: todo
  nodes.flush
  arcs.flush
  IO.println s!"GRAPH roots={roots.length} declarations={seen.size} references={count} postulates={axioms}"
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay seen
  for (n,c) in seen do
    let some copy := fresh.find? n | throwError "not regenerated {n}"
    unless kind copy == kind c && copy.type == c.type && copy.levelParams == c.levelParams &&
        copy.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
      throwError "changed declaration {n}"
  for n in roots do IO.println s!"REPLAYED {n}"
  controls fresh
  IO.println s!"FRESH OK roots={roots.length} declarations={seen.size}"

run_cmd Elab.Command.liftCoreM do
  let some dir ← IO.getEnv "ERDOS1189_GRAPH" | throwError "set ERDOS1189_GRAPH"
  audit dir

end ProofAudit1189
