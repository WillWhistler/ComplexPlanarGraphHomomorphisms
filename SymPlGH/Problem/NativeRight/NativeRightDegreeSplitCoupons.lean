module

public import SymPlGH.Problem.NativeRight.NativeRightDegreeSplitProgram
public import SymPlGH.Complexity.Structured.FramedListLookup
public import SymPlGH.Problem.Fielded.FieldedCheckerboardInitialRoster

/-!
# Read the original marked coupon at each emitted right split

The fixed local graph lookup reads the same generator numerals as
the source-one entrance owner menu. In particular it retains the
literal ordered ports of the indicated marked split.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers SymPlGH.TwoSorted.RightCarryLabel
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

private abbrev N := natBitEncoding
private abbrev Site := checkerboardSiteSocketControlBits
private abbrev Graph := optionBitEncoding (localCouponBits D.presentation)
private abbrev Row := prodBitEncoding N (Graph (D := D))
private abbrev Rows := listBitEncoding (Row (D := D))
private abbrev Gen := Generator period phasePeriod

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev Root := checkerboardInitialRootBits D.presentation

end SymPlGH.Record
