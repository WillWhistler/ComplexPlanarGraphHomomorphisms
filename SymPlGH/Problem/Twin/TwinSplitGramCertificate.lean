module

public import SymPlGH.Problem.Twin.TwinSplitNumericFiniteQuery
public import SymPlGH.Problem.ParallelWordProgram
public import SymPlGH.Problem.PrimePurification
public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
public import PlanarHom.ProductInterpolationReductions
public import SymPlGH.Problem.Public.PublicBitHardness
public import SymPlGH.Problem.Planar.PlanarHomMixedInverse
public import SymPlGH.Problem.Planar.PlanarHomAnswerWriter
public import PlanarHom.RawPartitionOutputBounds
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import PlanarHom.LocalProductRecode
public import SymPlGH.Problem.Twin.TwinIndicatorInterpolation
public import SymPlGH.Core.ComplexNormalizedGram

public import SymPlGH.Core.NonzeroRowCrossMinors
public import SymPlGH.Core.Finite.FinitePolynomialMatrixSpecialization
public import SymPlGH.Core.Finite.FiniteLaurentRowClearing
public import SymPlGH.Core.Finite.FiniteLaurentSymbolicMinors
public import SymPlGH.Bridge.PresentationComplexEmbedding
public import SymPlGH.Problem.CrossMinorTwinClasses

/-!
# An analytic certificate for the twin resource

An exact-field matrix whose complex image is a normalized Gram table
has the contraction and product-detection properties used by the
physical interpolation reduction. The row-class comparison is stated
separately: it is the generic-parameter part.
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement

/-- The chosen complex realization of a fixed GH coefficient field. -/
def ExactFieldPresentation.complexEmbedding
    (F : ExactFieldPresentation) : F.K →+* ℂ :=
  SymPlGH.Bridge.qbarComplexEmbedding.comp F.intoQbar

/-- The complex embedding of an exact field presentation is injective. -/
theorem ExactFieldPresentation.complexEmbedding_injective
    (F : ExactFieldPresentation) :
    Function.Injective F.complexEmbedding :=
  F.complexEmbedding.injective

/-- The fixed presentation has characteristic zero through its
embedding into the algebraic closure of the rationals. -/
theorem ExactFieldPresentation.charZero (F : ExactFieldPresentation) :
    CharZero F.K := by
  constructor
  intro a b h
  apply (Nat.cast_injective (R := Qbar))
  simpa only [map_natCast] using congrArg F.intoQbar h

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH

end SymPlGH.GHStatement
