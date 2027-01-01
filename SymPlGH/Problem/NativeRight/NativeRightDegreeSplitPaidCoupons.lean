module

public import SymPlGH.Problem.NativeRight.NativeRightDegreeSplitCoupons
public import SymPlGH.Problem.Entrance.EntranceFixedCouponPayment

/-!
# Emit the paid old split coupons of each original right vertex

The original right root supplies the signed arm word and mark product.
Its counted suffix positions select the fixed pre-fired split graphs
with their actual field factors and original ordered physical ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers SymPlGH.TwoSorted.RightCarryLabel SymPlGH.TwoSorted.NativeSourceOneRoster
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

private abbrev N := natBitEncoding
private abbrev Site := checkerboardSiteSocketControlBits
private abbrev K := D.presentation.field.K
private abbrev Paid := LocalCoupon D.presentation × K (D := D)
private abbrev PaidBits := prodBitEncoding (localCouponBits D.presentation) (paidEntranceFieldBits D.presentation)
private abbrev Row := prodBitEncoding N (optionBitEncoding (PaidBits (D := D)))
private abbrev Rows := listBitEncoding (Row (D := D))
private abbrev Root := checkerboardInitialRootBits D.presentation

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod)

end SymPlGH.Record
