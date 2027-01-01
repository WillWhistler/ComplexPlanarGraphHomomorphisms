module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryOpenCSP
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPRaw
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceCriterion
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuReverseIncidenceProgram

/-!
# Exact numbered scopes of an all-negative boundary substitution

The generic open-CSP writer numbers each original variable first and
then one internal-variable block per source occurrence. These lemmas
identify every printed right-row port with its physical gadget mate.
In particular, two distinct boundary ports may read the same original
source variable; no injectivity of a source scope is used.

To obtain `RawPlanarIncidenceValid` from the physical substitution,
the remaining incidence builder must print the generic writer's
occurrence-major right rows and pad its left rows with one empty row
per copied free circle. It must then prove exact base-numeric equality,
complete edge incidence, accepted variable rotations, and planarity
for that padded code. The physical reverse extractor alone
does not retain the circle rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical

variable {F : Type} [Field F] {d n : ℕ}

/-- The generic substitution allocates an isolated internal variable
for each free gadget circle at each source occurrence. -/
theorem PaletteFormalBoundary.openCSPSubstitutionVariableCount_eq
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n)) :
    openCSPSubstitutionVariableCount source.val
        diagram.toOpenCSPWitness =
      source.val.variableCount + source.val.constraints.length *
        (Fintype.card {vertex : Fin diagram.gadget.shape.vertexCount //
          (diagram.cert.labels vertex).1 = false} +
          diagram.gadget.shape.circles) := by
  have hcard : Fintype.card diagram.toOpenCSPWitness.Internal =
      Fintype.card {vertex : Fin diagram.gadget.shape.vertexCount //
        (diagram.cert.labels vertex).1 = false} +
        diagram.gadget.shape.circles := by
    change Fintype.card
      ({vertex : Fin diagram.gadget.shape.vertexCount //
        (diagram.cert.labels vertex).1 = false} ⊕
        Fin diagram.gadget.shape.circles) = _
    simp
  exact congrArg (fun k => source.val.variableCount +
    source.val.constraints.length * k) hcard

end SymPlGH.Bridge
