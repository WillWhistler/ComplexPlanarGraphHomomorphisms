module

public import SymPlGH.Problem.BlackFace.BlackFaceScaledScalar

/-!
# Scalar correction for all written checkerboard coupons

Each site and signed edge contributes its own known scalar. The
site factor includes the zero-arity sites and is independent of
the fine colour chosen at the site. The ordered face factor is
accounted for separately by the product and counit counts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Source SymPlGH.TwoSorted
open scoped BigOperators Classical

variable {l r d : ℕ} {P : Presentation l r} (source : FieldedInput P)
abbrev BlackFaceLocalScales.graph := source.graph
open BlackFaceLocalScales
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap source.graph))).1 = true)
variable (seed : PublicBlackDart source.graph)

abbrev BlackFaceLocalScales.Shape := publicCheckerboardShape (graph source) success seed
abbrev BlackFaceLocalScales.V := Fin (Shape source success seed).vertexCount
private abbrev Boundary := PublicCheckerboardBoundary (graph source) success seed
abbrev Assignment_blackFaceLocalScales := PublicBlockAssignment (graph source) l r
abbrev BlackFaceLocalScales.Signed := PublicNegativeEdge (graph source) success
local notation "negative" => computedPublicNegativeEdge (graph source) success
local notation "Choice" => PublicCheckerboardChoice (graph source) success seed l r

variable (basis : Domain d ≃ Fin l × Fin l) (primal dual : Fin l → Fin r → P.field.K)
variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
variable (signed : Fin l → Fin r → P.field.K) (normalizer : P.field.K)
variable (productScale traceScale : P.field.K)
variable (siteScale : PublicBlockVertex source.graph → P.field.K) (edgeScale : Signed source success → P.field.K)
variable (table : ∀ v : V source success seed, Signature P.field.K d ((Shape source success seed).arity v))
variable (coupon : ∀ v : V source success seed, PublicCheckerboardChoice (graph source) success seed l r v →
  Signature P.field.K d ((Shape source success seed).arity v))
variable (leftCode rightCode : Record.Assignment_blackFaceLocalScales source → Signed source success → Domain d)
variable (signedTable : Signed source success → Domain d → Domain d → P.field.K)

local notation "diagram" => publicCheckerboardDiagram (graph source) success seed table
local notation "traces" => checkerboardUnopenedScaledTrace (graph source) basis seed productScale traceScale
local notation "closing" => checkerboardSelectedScaledTrace (graph source) success basis seed productScale traceScale

attribute [local irreducible] publicExteriorRawShapeProgram numberedCheckerboardProgram
  MapCode.orbitPortList otherBlackFaceRoots

/-- The geometric coupon scales retained in the fielded input read. -/
def checkerboardCouponScale : P.field.K :=
  (∏ v, siteScale v) * (∏ e, edgeScale e) * checkerboardFaceScale source.graph seed productScale traceScale

end SymPlGH.Record
