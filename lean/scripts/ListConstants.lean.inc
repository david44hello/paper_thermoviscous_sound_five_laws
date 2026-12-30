-- Copyright (C) Dave Goel 2026--now. See LICENSE.
import Lean
open Lean

/-- `name` as a name literal that leanexport's `Syntax.decodeNameLit` reads back as `name`: digits for a numeric
component, `Name.escapePart` («...» when needed) for a string one.  `Name.toString` never escapes a name with macro
scopes (`deriving DecidableEq` makes `T.match_on_same_ctor._@.M._hyg.95`), and leanexport panics on those. -/
def nameLiteral (name : Name) : Except String String := do
  let parts ← name.componentsRev.reverse.mapM fun
    | .str _ part => match Name.escapePart part with
      | some escaped => pure escaped
      | none => throw s!"cannot write {name} as a name literal (a component contains »)"
    | .num _ index => pure (toString index)
    | .anonymous => throw s!"anonymous component in {name}"
  return ".".intercalate parts

def main (oleanFiles : List String) : IO Unit := do
  for file in oleanFiles do
    let server : System.FilePath := file ++ ".server"
    let privateFile : System.FilePath := file ++ ".private"
    let split ← server.pathExists
    unless split == (← privateFile.pathExists) do
      throw (IO.userError s!"missing counterpart artifact for {file}")
    let files : Array System.FilePath :=
      if split then #[file, server, privateFile] else #[file]
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back?
      | throw (IO.userError s!"incomplete module data for {file}")
    unless data.isModule == split do
      throw (IO.userError s!"wrong module mode for {file}")
    for info in data.constants do
      if info.isUnsafe || info.isPartial then
        IO.eprintln s!"excluded compiler declaration: {info.name}"
      else
        match nameLiteral info.name with
        | .ok literal => IO.println literal
        | .error message => throw (IO.userError message)
