module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceRows
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedInverseCurlWriter

/-!
# Finite fixed physical resources for an actual-swap CSP compiler

The compiler fixes one exact diagonal seed per signature of a finite
weighted language, one weighted two-wire crossing, one projective
reciprocal crossing, and one projective reciprocal curl. These are
complete actual fixed-palette codes. Their embedded palette labels
are finite compiler data, while the two unit scalars are explicit
metadata for exact recovery over a supplied field presentation.

The bundle does not assert that arbitrary palettes contain these
gadgets. It also does not supply the still-needed costed shrinking
identification loop for repeated-variable scopes or a closed official
query writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- All finite palette-dependent local codes and scalar metadata
needed by the present physical routing and identification interfaces.
The exact diagonal seed condition is a substantive hypothesis for the
chosen fixed CSP language. -/
structure FixedActualCSPRoutingResources
    (palette : Palette F d) (L : WeightedLanguage F d) where
  seed : FixedActualCSPSeedResources palette L
  weight : Domain d → Domain d → F
  weight_nonzero : ∀ x y, weight x y ≠ 0
  crossing : ActualPaletteFixedWidthOperator palette 2
  crossing_matrix : crossing.val.operatorMatrix =
    weightedSwapMatrix weight
  inverseCrossing : ActualPaletteFixedWidthOperator palette 2
  inverseCrossingScalar : Fˣ
  inverseCrossing_matrix : inverseCrossing.val.operatorMatrix =
    weightedSwapMatrix
      (fun x y => (inverseCrossingScalar : F) *
        (weight y x)⁻¹)
  inverseCurl : ActualPaletteFixedWidthOperator palette 1
  inverseCurlScalar : Fˣ
  inverseCurl_matrix : inverseCurl.val.operatorMatrix =
    (inverseCurlScalar : F) • Matrix.diagonal
      (fun assignment : Fin 1 → Domain d =>
        (weight (assignment 0) (assignment 0))⁻¹)

namespace FixedActualCSPRoutingResources

variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- An actual inverse-curl code at every shrinking width is compiled
from the single fixed one-wire resource. -/
theorem inverseCurl_atWidth
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ) :
    ∃ wide : ActualPaletteFixedWidthOperator palette (left + 1),
      (actualFixedInverseCurlWriter palette signatureEncoding
        R.inverseCurl).run left = wide.asAnyWidth ∧
      wide.val.operatorMatrix =
        (R.inverseCurlScalar : F) • Matrix.diagonal
          (fun assignment : Fin (left + 1) → Domain d =>
            (adjacentCurlTable left R.weight assignment)⁻¹) :=
  actualFixedInverseCurlWriter_matrix palette signatureEncoding
    R.weight R.inverseCurl R.inverseCurlScalar
    R.inverseCurl_matrix left

end FixedActualCSPRoutingResources

end SymPlGH.Bridge
