module

public import SymPlGH.Bridge.Rational.RationalPairedPivotTranscriptGatherMinor
public import SymPlGH.Bridge.Rational.RationalTwoPassInverseBothSweepsFinite
public import SymPlGH.Complexity.Structured.RationalPairedProjectionCupRowsProgram

/-!
# Projection cup rows with a computed selected-minor inverse

The paired pivot transcript selects coefficient rows and columns.
The source-paid gatherer prints their square minor, the two-pass
inverse program inverts it, and the projection cup printer
consumes that computed inverse. Every stage is a standard polynomial
bit-time `Program`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev Q_rationalPairedProjectionCupComputedRowsProgram := ratBitEncoding
abbrev QL_rationalPairedProjectionCupComputedRowsProgram := listBitEncoding Q_rationalPairedProjectionCupComputedRowsProgram
abbrev QLL_rationalPairedProjectionCupComputedRowsProgram := listBitEncoding QL_rationalPairedProjectionCupComputedRowsProgram
abbrev N_rationalPairedProjectionCupComputedRowsProgram := natBitEncoding
abbrev NL_rationalPairedProjectionCupComputedRowsProgram := listBitEncoding N_rationalPairedProjectionCupComputedRowsProgram
abbrev U_rationalPairedProjectionCupComputedRowsProgram := listBitEncoding unitBitEncoding
abbrev EdgePair_rationalPairedProjectionCupComputedRowsProgram := prodBitEncoding N_rationalPairedProjectionCupComputedRowsProgram N_rationalPairedProjectionCupComputedRowsProgram
abbrev EdgePairs_rationalPairedProjectionCupComputedRowsProgram := listBitEncoding EdgePair_rationalPairedProjectionCupComputedRowsProgram
abbrev Source_rationalPairedProjectionCupComputedRowsProgram := prodBitEncoding QLL_rationalPairedProjectionCupComputedRowsProgram NL_rationalPairedProjectionCupComputedRowsProgram
abbrev WithMarkers_rationalPairedProjectionCupComputedRowsProgram := prodBitEncoding Source_rationalPairedProjectionCupComputedRowsProgram U_rationalPairedProjectionCupComputedRowsProgram
abbrev Input_rationalPairedProjectionCupComputedRowsProgram := prodBitEncoding WithMarkers_rationalPairedProjectionCupComputedRowsProgram EdgePairs_rationalPairedProjectionCupComputedRowsProgram
abbrev RationalPairedProjectionCupComputedRowsProgram.Family :=
  prodBitEncoding (prodBitEncoding QLL_rationalPairedProjectionCupComputedRowsProgram QLL_rationalPairedProjectionCupComputedRowsProgram) NL_rationalPairedProjectionCupComputedRowsProgram
open RationalPairedProjectionCupComputedRowsProgram
abbrev Cleared_rationalPairedProjectionCupComputedRowsProgram :=
  listBitEncoding
    (prodBitEncoding (listBitEncoding intBitEncoding)
      intBitEncoding)

/-- Compute the paired selected rows and columns together with the
exact inverse of their selected minor. -/
noncomputable def rationalPairedProjectionComputedFamilyProgram :
    Program (List (List ℚ) × List ℕ)
      ((List (List ℚ) × List (List ℚ)) × List ℕ)
      Source_rationalPairedProjectionCupComputedRowsProgram Family := by
  let source := Program.identity Source_rationalPairedProjectionCupComputedRowsProgram
  let selected :=
    (rationalPairedPivotSelectedCoefficientRowsProgram
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).comp source
  let rows := (projectFirst QLL_rationalPairedProjectionCupComputedRowsProgram NL_rationalPairedProjectionCupComputedRowsProgram).comp selected
  let columns := (projectSecond QLL_rationalPairedProjectionCupComputedRowsProgram NL_rationalPairedProjectionCupComputedRowsProgram).comp selected
  let minor := rationalPairedPivotGatherMinorProgram.comp source
  let inverse :=
    (rationalTwoPassInverseProgram
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).comp minor
  exact (rows.fanout inverse).fanout columns

/-- The computed family program computes the projection family. -/
@[simp] theorem rationalPairedProjectionComputedFamilyProgram_run
    (source : List (List ℚ) × List ℕ) :
    let selected :=
      (rationalPairedPivotSelectedCoefficientRowsProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run source
    rationalPairedProjectionComputedFamilyProgram.run source =
      ((selected.1,
        (rationalTwoPassInverseProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
            (rationalPairedPivotGatherMinorProgram.run source)),
        selected.2) := by
  simp [rationalPairedProjectionComputedFamilyProgram]

/-- Print rational projection cup rows from source data alone. -/
noncomputable def rationalPairedProjectionCupComputedRationalRowsProgram :
    Program (((List (List ℚ) × List ℕ) × List Unit) ×
      List (ℕ × ℕ))
      (List (List ℚ)) Input_rationalPairedProjectionCupComputedRowsProgram QLL_rationalPairedProjectionCupComputedRowsProgram := by
  let retained := projectFirst WithMarkers_rationalPairedProjectionCupComputedRowsProgram EdgePairs_rationalPairedProjectionCupComputedRowsProgram
  let triangles := projectSecond WithMarkers_rationalPairedProjectionCupComputedRowsProgram EdgePairs_rationalPairedProjectionCupComputedRowsProgram
  let source := (projectFirst Source_rationalPairedProjectionCupComputedRowsProgram U_rationalPairedProjectionCupComputedRowsProgram).comp retained
  let markers := (projectSecond Source_rationalPairedProjectionCupComputedRowsProgram U_rationalPairedProjectionCupComputedRowsProgram).comp retained
  let family := rationalPairedProjectionComputedFamilyProgram.comp
    source
  exact rationalKernelProjectionCupRowsProgram.comp
    ((family.fanout markers).fanout triangles)

/-- The computed rational rows program computes the projection rows. -/
@[simp] theorem rationalPairedProjectionCupComputedRationalRowsProgram_run
    (source : List (List ℚ) × List ℕ)
    (markers : List Unit)
    (triangles : List (ℕ × ℕ)) :
    let family :=
      rationalPairedProjectionComputedFamilyProgram.run source
    rationalPairedProjectionCupComputedRationalRowsProgram.run
        ((source, markers), triangles) =
      rationalKernelProjectionCupRowsProgram.run
        ((family, markers), triangles) := by
  simp [rationalPairedProjectionCupComputedRationalRowsProgram]

/-- Print cleared projection cup rows from source data alone,
computing the paired selected minor and its rational inverse. -/
noncomputable def rationalPairedProjectionCupComputedRowsProgram :
    Program (((List (List ℚ) × List ℕ) × List Unit) ×
      List (ℕ × ℕ))
      (List (List ℤ × ℤ)) Input_rationalPairedProjectionCupComputedRowsProgram Cleared_rationalPairedProjectionCupComputedRowsProgram := by
  let retained := projectFirst WithMarkers_rationalPairedProjectionCupComputedRowsProgram EdgePairs_rationalPairedProjectionCupComputedRowsProgram
  let triangles := projectSecond WithMarkers_rationalPairedProjectionCupComputedRowsProgram EdgePairs_rationalPairedProjectionCupComputedRowsProgram
  let source := (projectFirst Source_rationalPairedProjectionCupComputedRowsProgram U_rationalPairedProjectionCupComputedRowsProgram).comp retained
  let markers := (projectSecond Source_rationalPairedProjectionCupComputedRowsProgram U_rationalPairedProjectionCupComputedRowsProgram).comp retained
  let family := rationalPairedProjectionComputedFamilyProgram.comp
    source
  exact rationalKernelProjectionCupClearedRowsProgram.comp
    ((family.fanout markers).fanout triangles)

/-- The computed rows program computes the projection cup rows. -/
@[simp] theorem rationalPairedProjectionCupComputedRowsProgram_run
    (source : List (List ℚ) × List ℕ)
    (markers : List Unit)
    (triangles : List (ℕ × ℕ)) :
    let selected :=
      (rationalPairedPivotSelectedCoefficientRowsProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run source
    let minor := rationalPairedPivotGatherMinorProgram.run source
    rationalPairedProjectionCupComputedRowsProgram.run
        ((source, markers), triangles) =
      rationalKernelProjectionCupClearedRowsProgram.run
        ((((selected.1,
            (rationalTwoPassInverseProgram
              rationalHistoryColumnCapConstant
              rationalHistoryColumnCapExponent).run minor),
          selected.2), markers), triangles) := by
  simp [rationalPairedProjectionCupComputedRowsProgram,
    rationalPairedProjectionComputedFamilyProgram]

end SymPlGH.Bridge
