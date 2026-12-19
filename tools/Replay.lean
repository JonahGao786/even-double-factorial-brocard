import Lean

/-!
Recheck the complete dependency closure of double_factorial_brocard.
Export and check are separate processes to keep peak memory low.
The checker starts from mkEmptyEnvironment, with no imported axioms,
and uses the same Lean.Kernel.Environment.replay as leanchecker --fresh.
-/

open Lean
set_option autoImplicit false

def target : Name := `double_factorial_brocard
def proofPath : System.FilePath := ".lake/build/brocard-proof.data"
def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]

def checkKind (ci : ConstantInfo) : IO Unit := do
  if ci.isPartial || ci.isUnsafe then
    throw <| IO.userError s!"Partial or unsafe declaration {ci.name}"
  if ci.isAxiom && !permitted.contains ci.name then
    throw <| IO.userError s!"Axiom outside the allowed set: {ci.name}"
  if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains ci.name then
    throw <| IO.userError s!"Disallowed constant {ci.name}"

def closure (src : Environment) : IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := [target]
  let mut seen : Std.HashMap Name ConstantInfo := {}
  repeat
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    let some ci := src.find? name | throw <| IO.userError s!"Unresolved declaration: {name}"
    checkKind ci
    seen := seen.insert name ci
    if let .inductInfo iv := ci then todo := iv.all ++ todo
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then todo := d :: todo
  return seen

def required : List Name := [
  `Nat.doubleFactorial, `Brocard.small, `Brocard.Sieve.finite, `Brocard.Sieve.advance,
  `Brocard.large, `Brocard.factorial_loss, `Brocard.growth, `Brocard.oriented,
  `OAI.NumberTheory.Beal.Cyclic.global_of_spectral,
  `OAI.NumberTheory.Beal.Spectral.inequality, target]

def inspect (entries : Std.HashMap Name ConstantInfo) : IO Unit := do
  let mut axs : List Name := []
  let mut thms := 0
  for (name, ci) in entries do
    checkKind ci
    if ci.isAxiom then axs := name :: axs
    if let .thmInfo _ := ci then thms := thms + 1
  for name in required do
    unless entries.contains name do throw <| IO.userError s!"Missing dependency {name}"
  IO.println s!"Proof closure: {entries.size} declarations, {thms} theorems."
  IO.println s!"Reachable axioms: {axs}"
  IO.println "All declarations in the closure passed the axiom, safety and totality checks."
  (← IO.getStdout).flush

def exportProof : IO Unit := do
  IO.println s!"Reading types and proof bodies from Brocard, target {target}."
  (← IO.getStdout).flush
  let src ← Lean.importModules #[{module := `Brocard}] {}
  let entries ← closure src
  inspect entries
  let constants := entries.toArray.map Prod.snd
  Lean.saveModuleData proofPath `BrocardProof
    { isModule := false, imports := #[], constNames := constants.map (·.name),
      constants, extraConstNames := #[], entries := #[] }
  IO.println "Export complete, with no imports."

def checkProof : IO Unit := do
  let (data, _) ← Lean.readModuleData proofPath
  unless data.imports.isEmpty do throw <| IO.userError "Proof export contains imports"
  let mut entries : Std.HashMap Name ConstantInfo := {}
  for ci in data.constants do
    if entries.contains ci.name then throw <| IO.userError s!"Duplicate declaration {ci.name}"
    entries := entries.insert ci.name ci
  inspect entries
  IO.println "Starting Lean.Kernel.Environment.replay in a fresh, empty kernel environment."
  (← IO.getStdout).flush
  let fresh ← mkEmptyEnvironment
  let verified ← fresh.toKernelEnv.replay entries
  for (n, ci) in entries do
    let some got := verified.find? n | throw <| IO.userError s!"Not replayed: {n}"
    unless got.type == ci.type do throw <| IO.userError s!"Type mismatch for {n}"
  for n in required do IO.println s!"Replayed {n}"
  let some (.thmInfo th) := verified.find? target | throw <| IO.userError "Target is not a theorem"
  let some (.thmInfo original) := entries[target]? | throw <| IO.userError "Missing target proof"
  unless th.value == original.value do throw <| IO.userError "Target proof mismatch"
  IO.println s!"Kernel replay succeeded. All {entries.size} types and the final proof matched."

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  match args with
  | ["export"] => exportProof
  | ["check"] => checkProof
  | _ => throw <| IO.userError "Expected export or check"
