module

public import SymPlGH.Problem.BlackFace.BlackFaceSquareGaugeScalar

/-!
# Normalized public value of the written checkerboard diagram

The supplied local tables on the writer's shape use the computed
trace at each unopened face. Closing the selected contour with its
ordered trace and applying the edge normalization recovers the
original marked counting value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Source SymPlGH.TwoSorted
open scoped BigOperators Classical

variable {l r d : ℕ} {P : Presentation l r} (source : FieldedInput P)
abbrev BlackFaceWrittenValue.graph := source.graph
open BlackFaceWrittenValue
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap source.graph))).1 = true)
variable (seed : PublicBlackDart source.graph)

abbrev BlackFaceWrittenValue.Shape := publicCheckerboardShape (graph source) success seed
abbrev BlackFaceWrittenValue.V := Fin (Shape source success seed).vertexCount
private abbrev Boundary := PublicCheckerboardBoundary (graph source) success seed
abbrev Assignment_blackFaceWrittenValue := PublicBlockAssignment (graph source) l r
abbrev BlackFaceWrittenValue.Signed := PublicNegativeEdge (graph source) success
local notation "negative" => computedPublicNegativeEdge (graph source) success
local notation "Choice" => PublicCheckerboardChoice (graph source) success seed l r

variable (basis : Domain d ≃ Fin l × Fin l) (primal dual : Fin l → Fin r → P.field.K)
variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
variable (signed : Fin l → Fin r → P.field.K) (normalizer : P.field.K)
variable (table : ∀ v : V source success seed, Signature P.field.K d ((Shape source success seed).arity v))
variable (coupon : ∀ v : V source success seed, PublicCheckerboardChoice (graph source) success seed l r v →
  Signature P.field.K d ((Shape source success seed).arity v))
variable (leftCode rightCode : Record.Assignment_blackFaceWrittenValue source → Signed source success → Domain d)
variable (signedTable : Signed source success → Domain d → Domain d → P.field.K)

local notation "diagram" => publicCheckerboardDiagram (graph source) success seed table
local notation "traces" => checkerboardUnopenedTrace (graph source) basis seed
local notation "closing" => checkerboardSelectedTrace (graph source) success basis seed

attribute [local irreducible] publicExteriorRawShapeProgram numberedCheckerboardProgram
  MapCode.orbitPortList otherBlackFaceRoots

end SymPlGH.Record
