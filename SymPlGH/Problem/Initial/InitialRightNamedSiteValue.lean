module

public import SymPlGH.Problem.Initial.InitialRightInterleavedPiece
public import SymPlGH.Problem.Initial.InitialRightSiteNormalizedValue

/-!
# Read the normalized right vertex by its actual seam names

The full field value is unchanged when the ordered physical
colour assignment is given by the original fine lane names.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.OriginalRightSiteDecoder

open SymPlGH.TwoSorted FieldReaderCycle MarkedRectangularOperator NativeOrderedRailPiece
open SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
open scoped Classical BigOperators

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
local notation "Slots" => InterleavedRightSitePort DL DR C divides twoPower (one) m
local notation "scan" => C.interleavedRightSitePortPosition DL DR divides twoPower (one) m live
local notation "Colour" => Fin q ⊕ Fin q
local notation "embed" => D.presentation.field.complexEmbedding
local notation "K" => D.presentation.field.K

end SymPlGH.Record.OriginalRightSiteDecoder
