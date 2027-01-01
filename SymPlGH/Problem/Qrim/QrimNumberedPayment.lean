module

public import SymPlGH.Problem.Qrim.QrimNumberedNetwork
public import SymPlGH.Problem.TwoSorted.TwoSortedSingleResidueEdgeScale

/-!
# Cost the Q-rim correction from the issued numeric lists

Each directed return contributes its exact paid crossing multiplier.
Every private Q vertex contributes one fixed column-fibre width.
The same program accepts their inverses for direct normalization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity (MixedCode)
open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.Statement

abbrev N_qrimNumberedPayment := natBitEncoding
abbrev Word_qrimNumberedPayment := listBitEncoding N_qrimNumberedPayment
abbrev Sites_qrimNumberedPayment := listBitEncoding qrimPrivateSiteBits
abbrev QrimNumberedPayment.Counts := prodBitEncoding Word_qrimNumberedPayment Word_qrimNumberedPayment
open QrimNumberedPayment

/-- The exponent counts are actual private names from the same graph
writer, encoded in unary using the emitted list frames. -/
def numberedQrimPaymentProgram (F : ExactFieldPresentation) (crossing width : F.K) :
    Program QrimNumberedVertices F.K qrimNumberedVerticesBits F.toValueCodecPresentation.bitEncoding := by
  let P := F.toValueCodecPresentation
  let darts := (projectFirst Word_qrimNumberedPayment Word_qrimNumberedPayment).comp (projectFirst Counts Sites_qrimNumberedPayment)
  let columns := projectSecond Counts Sites_qrimNumberedPayment
  let nCross := (framedListLengthUnary N_qrimNumberedPayment).comp darts
  let nCol := (framedListLengthUnary qrimPrivateSiteBits).comp columns
  let crossPower := P.fieldPowerMarkersProgram.comp
    ((constant qrimNumberedVerticesBits P.bitEncoding crossing).fanout (unaryMarkers.comp nCross))
  let colPower := P.fieldPowerMarkersProgram.comp
    ((constant qrimNumberedVerticesBits P.bitEncoding width).fanout (unaryMarkers.comp nCol))
  exact P.multiplicationProgram.comp (crossPower.fanout colPower)

theorem numberedQrimPaymentProgram_run (F : ExactFieldPresentation) (crossing width : F.K)
    (issued : QrimNumberedVertices) :
    (numberedQrimPaymentProgram F crossing width).run issued = crossing^issued.1.1.length * width^issued.2.length := by
  simp [numberedQrimPaymentProgram,unaryMarkers]
  rfl

/-- Price the same completed contact lists used by the issued mixed
query at its fixed paid field and original return label. -/
def numberedPaidQrimCorrectionProgram (F : ExactFieldPresentation) (crossing width : F.Kˣ)
    (returnLabel : ℕ) : Program (MixedCode × List Bool) F.K qrimMixedRowsBits
      F.toValueCodecPresentation.bitEncoding :=
  (numberedQrimPaymentProgram F (↑crossing)⁻¹ (↑width)⁻¹).comp
    (numberedQrimVerticesProgram.comp
      (numberedQrimContactRowsProgram.comp (numberedQrimMixedInputProgram returnLabel)))

theorem numberedPaidQrimCorrectionProgram_run (F : ExactFieldPresentation) (crossing width : F.Kˣ)
    (returnLabel : ℕ) (g : MixedCode) (sides : List Bool) :
    let issued := numberedQrimVerticesProgram.run
      (numberedQrimContactRowsProgram.run ((numberedQrimMixedInputProgram returnLabel).run (g,sides)))
    (numberedPaidQrimCorrectionProgram F crossing width returnLabel).run (g,sides) =
      (((crossing : F.K)^issued.1.1.length) * ((width : F.K)^issued.2.length))⁻¹ := by
  let issued := numberedQrimVerticesProgram.run
    (numberedQrimContactRowsProgram.run ((numberedQrimMixedInputProgram returnLabel).run (g,sides)))
  change (numberedQrimPaymentProgram F (↑crossing)⁻¹ (↑width)⁻¹).run issued =
    (((crossing : F.K)^issued.1.1.length) * ((width : F.K)^issued.2.length))⁻¹
  calc
    _ = (↑crossing : F.K)⁻¹^issued.1.1.length * (↑width : F.K)⁻¹^issued.2.length :=
      numberedQrimPaymentProgram_run _ _ _ _
    _ = _ := by rw [mul_inv_rev, inv_pow, inv_pow, mul_comm]

end SymPlGH.TwoSorted
