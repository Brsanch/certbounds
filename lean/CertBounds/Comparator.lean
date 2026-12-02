/-
SPDX-License-Identifier: MIT

L3 declaration comparator, pinned by SHA-256 in `src/certbounds/lean_l3.py`.

`#certbounds_l3_check D : T` succeeds only when
* `D` is the exact (fully qualified, unresolved) name of a `theorem` in the
  environment,
* the stored type of `D` is syntactically equal (`Expr` equality after
  instantiating metavariables) to the elaboration of `T`, the statement that
  `src/certbounds/lean_l3.py` generates from the cell's parameters, and
* every axiom `D` depends on is one of `propext`, `Classical.choice`,
  `Quot.sound`. `sorry` (`sorryAx`), `native_decide` (`Lean.ofReduceBool`,
  `Lean.trustCompiler`), and custom axioms are rejected.

On success it logs `CERTBOUNDS_L3_OK <D>`; on failure it raises an error
starting with `CERTBOUNDS_L3_FAIL <D>`, so `lean` exits nonzero.
-/
import Lean

namespace CertBounds.Comparator

open Lean Elab Command Meta

/-- The v1.2 axiom allow-list. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

syntax (name := l3Check) "#certbounds_l3_check " ident " : " term : command

@[command_elab l3Check] def elabL3Check : CommandElab := fun stx => do
  match stx with
  | `(#certbounds_l3_check $id:ident : $t:term) => do
    let declName := id.getId.eraseMacroScopes
    let env ← getEnv
    let some ci := env.find? declName
      | throwError "CERTBOUNDS_L3_FAIL {declName}: declaration not found"
    unless ci matches .thmInfo _ do
      throwError "CERTBOUNDS_L3_FAIL {declName}: not a theorem"
    let expected ← liftTermElabM do
      let e ← Term.elabType t
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    if expected.hasMVar || expected.hasFVar then
      throwError "CERTBOUNDS_L3_FAIL {declName}: canonical statement did not elaborate to a closed term"
    unless ci.type == expected do
      throwError "CERTBOUNDS_L3_FAIL {declName}: statement mismatch{indentExpr ci.type}\nexpected{indentExpr expected}"
    let axs ← collectAxioms declName
    let bad := axs.filter fun a => !allowedAxioms.contains a
    unless bad.isEmpty do
      throwError "CERTBOUNDS_L3_FAIL {declName}: disallowed axioms {bad.toList}"
    logInfo m!"CERTBOUNDS_L3_OK {declName} axioms={axs.toList}"
  | _ => throwUnsupportedSyntax

end CertBounds.Comparator
