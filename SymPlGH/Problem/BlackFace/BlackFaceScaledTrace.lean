module

public import SymPlGH.Problem.BlackFace.BlackFaceStitchCounts
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Problem.BlackFace.BlackFaceHostPatchValue
public import Mathlib.LinearAlgebra.Matrix.Trace
public import SymPlGH.Problem.BlackFace.BlackFaceOriginalWireRead
/-!
# Scalar reads of the ordered face substitutions

Each retained contour keeps its original port order. A scaled
product contributes once at every trivalent stitch, and the
scaled counit contributes once when that contour closes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Source SymPlGH.TwoSorted
open scoped BigOperators Classical

variable (input : PlaneInput)
abbrev BlackFaceScaledTrace.map := publicBlockFaceMap input
open BlackFaceScaledTrace
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable {K : Type} {l d : ℕ} (basis : Domain d ≃ Fin l × Fin l)
variable (seed : PublicBlackDart input)

private theorem oldWell : (map input).WellFormed :=
  let graph := input.toOrdinaryInput
  (graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)).1

private abbrev lengthAt := (MapCode.orbitPortList ((map input).facePermutation (oldWell input)) seed.val).length
abbrev BlackFaceScaledTrace.faces := PublicCheckerboardTrace input seed
abbrev BlackFaceScaledTrace.width := publicCheckerboardTraceWidth input seed
abbrev BlackFaceScaledTrace.boundary := PublicCheckerboardBoundary input success seed

attribute [local irreducible] publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots numberedCheckerboardProgram

variable (productScale traceScale : K)

/-- The total product of the face scalars over the original
contours, including the selected closing network. -/
def checkerboardFaceScale [CommMonoid K] : K :=
  traceScale ^ checkerboardCounitCount input seed *
    productScale ^ (input.val.edges.length - checkerboardCounitCount input seed)

variable [Field K]

/-- The closing table with its exact product and counit factors. -/
def checkerboardSelectedScaledTrace (pins : boundary input success seed → Domain d) : K :=
  (traceScale * productScale ^ (Fintype.card (boundary input success seed) - 1)) *
    checkerboardSelectedTrace input success basis seed pins

/-- A retained trace coupon with its exact product and counit factors. -/
def checkerboardUnopenedScaledTrace (f : faces input seed) (pins : Fin (width input seed f) → Domain d) : K :=
  (traceScale * productScale ^ (width input seed f - 1)) * checkerboardUnopenedTrace input basis seed f pins

variable (product : Signature K d 3) (counit : Signature K d 1)
variable (productRead : product = fun pins => productScale * hostProductTensor basis pins)
variable (counitRead : counit = fun pins => traceScale * hostTraceTensor basis pins)

end SymPlGH.Record
