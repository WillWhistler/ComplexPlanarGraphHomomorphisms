module

public import SymPlGH.Problem.BlackFace.BlackFaceScaledTrace
public import SymPlGH.Problem.BlackFace.BlackFaceWrittenValue

/-!
# Factor the native face scales out of the public value

The common factor has one counit scale per black face and one
product scale per remaining occurrence. A choice of scaled
Frobenius product and counit then gives the public power correction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open scoped BigOperators Classical

variable {l r d : ℕ} {P : Presentation l r} (source : FieldedInput P)
abbrev BlackFaceScaledScalar.graph := source.graph
open BlackFaceScaledScalar
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap source.graph))).1 = true)
variable (seed : PublicBlackDart source.graph)

private abbrev faces := PublicCheckerboardTrace source.graph seed
private abbrev width := publicCheckerboardTraceWidth source.graph seed
private abbrev ports := PublicCheckerboardBoundary source.graph success seed

variable (basis : Domain d ≃ Fin l × Fin l) (primal dual : Fin l → Fin r → P.field.K)
variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
variable (signed : Fin l → Fin r → P.field.K)
variable (productScale traceScale : P.field.K)

attribute [local irreducible] publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots numberedCheckerboardProgram

variable (normalizer : P.field.K)
variable (primalRead : ∀ x y, normalizer * primal x y = P.block x y)
variable (dualRead : ∀ x y, normalizer * dual x y * P.block x y = 1)
variable (squareGauge : ∀ x y, leftPhase x * rightPhase y * signed x y = P.block x y ^ 2)

end SymPlGH.Record
