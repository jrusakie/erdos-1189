import Lean.Util.Path

/-! Resolve module names under the exact search path supplied by lake env.
This file is run separately for each toolchain. It imports no project code. -/
open Lean

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "empty module list"
  for label in args do
    let mod := (label.splitOn ".").foldl Name.str Name.anonymous
    let resolved ← realPathNormalized (← findOLean mod)
    IO.println s!"ORIGIN\t{label}\t{resolved}"
