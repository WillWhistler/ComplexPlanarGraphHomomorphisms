module

public import SymPlGH.Problem.NativeRight.NativeRightTailSplitRectangle
public import SymPlGH.Problem.NativeRight.NativeRightDegreeSplitLabels

/-!
# Weld the right-tail coupons at their original shared suffix

The physical weld retains the first output arm, inserts the paid
occupied comparison on the shared old suffix, and attaches the
next piece at its actual directed parent cut.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {N : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "Label" => RightCarryLabel period phasePeriod
local notation "Gen" => Generator period phasePeriod
local notation "enc[" a "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) a
local notation "genRoster" => C.generatorRoster DL DR
local notation "coupons" => C.numberedGeneratorCoupons DL DR
local notation "Colour" => Fin q ⊕ Fin q
local notation "embed" => D.presentation.field.complexEmbedding

/-- The original individual carrier slot supplies the actual
paid occupied comparison on an internal suffix. -/
def paidRightSuffixComparison (suffix : Label) :
    MarkedRectangularOperator D.residuePalette (enc[suffix]).word (enc[suffix]).word
      (enc[suffix]).currents (enc[suffix]).currents :=
  (genRoster).completedSelfComparisonRectangle coupons (.inl suffix)

/-- Exact field factor of the comparison on the old shared suffix. -/
def paidRightSuffixComparisonScale (suffix : Label) : D.presentation.field.K :=
  (genRoster).completedSelfComparisonRectangleScale coupons (.inl suffix)

/-- The embedded table of the paid right suffix comparison is its scale times the ambient inclusion
    of the suffix encoding composed with its adjoint. -/
theorem paidRightSuffixComparison_map (suffix : Label) :
    (C.paidRightSuffixComparison DL DR suffix).table.map embed =
      embed (C.paidRightSuffixComparisonScale DL DR suffix) •
        ((enc[suffix]).ambientInclusion * (enc[suffix]).ambientInclusionᴴ) :=
  (genRoster).completedSelfComparisonRectangle_map coupons (.inl suffix)

variable (s : RightCarryLabel.Adjacent period phasePeriod)

/-- Attach the continuation at the actual final output interval
of the paid split, through the occupied self-comparison. -/
def paidSplitAttachSuffix {k : ℕ} {v : Fin k → Bool} {p : Fin k → D.residuePalette.PortCurrent}
    (H : MarkedRectangularOperator D.residuePalette (enc[s.val.2]).word v (enc[s.val.2]).currents p) :
    MarkedRectangularOperator D.residuePalette
      (enc[RightCarryLabel.joined s]).word (Fin.append (enc[s.val.1]).word v)
      (enc[RightCarryLabel.joined s]).currents (Fin.append (enc[s.val.1]).currents p) :=
  (C.paidSplitRectangle DL DR s).seriesFinalOutput ((C.paidRightSuffixComparison DL DR s.val.2).series H)

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod)

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
