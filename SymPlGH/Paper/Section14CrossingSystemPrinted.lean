module

public import SymPlGH.Paper.Section14StepsCrossingSystem
public import SymPlGH.Structure.Primary.RootedEntrance

/-!
# Lemma 14.42 at a frame

The number field of the datum is closed under complex conjugation (the convention of Section 13, Theorem 13.32(a));
the even route carries it with the square roots as `D.ConjugationRoots`. With it, Lemma 14.42 holds under the
hypotheses of the print: finite type of `whm` at the two neutral terminals of either side, at the four legs of each
colour wire, and at the five wires. This is the form at a frame with its section variables; the form in the
setting of Section 14.6 is `lemma_14_42_printed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.StepsCrossingSystem

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough
  SymPlGH.Paper.StepsCrossingLabels SymPlGH.Paper.StepsCrossingStrings SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsClassChannel SymPlGH.Paper.StepsClassChannelAt
  SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsCrossingRight SymPlGH.Paper.StepsCrossingRightDisp
  SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsRuns
open scoped Kronecker
open SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsSquareClassWire
  SymPlGH.Paper.StepsCrossingSquaresAt FieldReaderCycle

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]
variable {period : ℕ} (wide : 2 ≤ period) (leftDivides : D.residuePalette.leftOrder ∣ period)
  (rightDivides : D.residuePalette.rightOrder ∣ period) (positive : 0 < q)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
  (Q : SquareClasses (blockMatrix D) Cl)
  (finite : (ResidueBoundaryGadget.rays D.residuePalette
    (operatorContour (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))).Finite)
  (finiteD : (ResidueBoundaryGadget.rays D.residuePalette
    (operatorContour (Fin.append (classWire D wide leftDivides rightDivides positive torsion had Q).word
      (classWire D wide leftDivides rightDivides positive torsion had Q).word)
      (Fin.append (classWire D wide leftDivides rightDivides positive torsion had Q).word
        (classWire D wide leftDivides rightDivides positive torsion had Q).word))).Finite)
  (periodPositive : 0 < period)

include wide leftDivides rightDivides positive torsion had finite finiteD in
/-- **Lemma 14.42** (`lemm:14.s.crossing`) at a frame. Let `whm` have finite type. Then there are encoder controls of
both sides such that, at finite type of `W`: for every wire type `X` of the system and every crossing of `X`, the passage
of the colour through `X` commutes with the passages of `𝔻` through the colour wire and through `X`, `𝔻_c` on the
one side being `𝔻_{c^X}` on the other; and the algebra of either side passes every wire `X` that its colour passes,
the inverse of that passage commuting with the passages of the colours through `X 𝒜` and `𝒜 X`. The number field is
the one of the datum, closed under complex conjugation (`roots`). -/
theorem lemma_14_42_frame (roots : D.ConjugationRoots)
    (finiteRows : (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => false)).Finite)
    (finiteCols : (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => true)).Finite)
    (finiteL : FiniteAt D (neutralChannelWord false)) (finiteR : FiniteAt D (neutralChannelWord true)) :
    ∃ (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
        D.presentation.field.complexEmbedding)
      (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q)
        D.presentation.field.complexEmbedding),
      (∀ (fW : (ResidueBoundaryGadget.rays D.residuePalette
          (operatorContour (squareWire D positive lc Q).matrices.word
            (squareWire D positive lc Q).matrices.word)).Finite)
        (e : WireExpr (SystemFactor D Q lc rc periodPositive)),
        (e.eval (SystemFactor.wire D wide leftDivides rightDivides positive torsion had Q lc rc
          (chordCols_of_finite D Q had periodPositive (roots_of_torsion D torsion) leftDivides rightDivides
            finiteCols) fW periodPositive)).Crosses (RDmat D Q)ᴴ) ∧
      AlgebraCrossing D lc (blockMatrix D) ∧ AlgebraCrossing D rc (blockMatrix D)ᵀ := by
  obtain ⟨conj, compatible⟩ := roots.1
  exact crossing_system_datum D wide leftDivides rightDivides positive torsion had Q finite finiteD periodPositive
    conj compatible finiteRows finiteCols finiteL finiteR

end SymPlGH.Paper.StepsCrossingSystem
