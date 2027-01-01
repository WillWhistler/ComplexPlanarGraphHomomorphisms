module

public import SymPlGH.Problem.Initial.InitialRightNamedSiteValue
public import SymPlGH.Problem.NativeRight.NativeRightSiteLegColumns

/-!
# The named right-site value is a sum of original leg products

The measured seam assignment follows the entire original fine word.
Every split reads the diagonal fine class and the two singleton host
columns at precisely the corresponding named angle.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record.OriginalRightSiteDecoder

open SymPlGH.TwoSorted FieldReaderCycle MarkedRectangularOperator SymPlGH.CopyPartition
open SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
open SymPlGH.Envelope
open scoped Classical Matrix BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {divides : phasePeriod ∣ period} {twoPower : ∃ a : ℕ, phasePeriod = 2^a}
  {x : FieldedNonzeroConnectedInput D.residuePalette}
  {v : Fin x.val.val.val.val.graph.val.rightVertices}
  (F : OriginalRightSiteDecoder DL DR C divides twoPower x v)

local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "m" => initialRightSiteArmCount D x v
local notation "live" => initialRightSiteArmCount_pos D x v
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (one) m j
local notation "enc[" j "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) tag[j]
local notation "Slots" => InterleavedRightSitePort DL DR C divides twoPower (one) m
local notation "scan" => C.interleavedRightSitePortPosition DL DR divides twoPower (one) m live
local notation "Colour" => Fin q ⊕ Fin q
local notation "embed" => D.presentation.field.complexEmbedding
local notation "K" => D.presentation.field.K
local notation "rows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2

end SymPlGH.Record.OriginalRightSiteDecoder
