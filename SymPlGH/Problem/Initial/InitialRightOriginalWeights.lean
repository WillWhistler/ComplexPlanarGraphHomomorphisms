module

public import SymPlGH.Problem.Initial.InitialRightMixedSourceColumns

/-!
# Original right source labels and unabridged weights

The numbered signed source reads its selected carry chart. The
right moment uses the inverse phase to the full original arm count,
and each physical dual host uses the reciprocal original block entry.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record.OriginalRightSiteDecoder

open SymPlGH.Source SymPlGH.CopyPartition
open SymPlGH.Envelope SymPlGH.TwoSorted NativeSourceOneRoster FieldReaderCycle MarkedRectangularOperator
open SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers SymPlGH.TwoSorted.RightCarryLabel
open PlanarHom MultiGraph Kasteleyn
open scoped Classical Matrix BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {divides : phasePeriod ∣ period} {twoPower : ∃ a : ℕ, phasePeriod = 2^a}
  {x : FieldedNonzeroConnectedInput D.residuePalette}
  {v : Fin x.val.val.val.val.graph.val.rightVertices}

private abbrev nativeEdges {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette) :=
  PublicNegativeEdge x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success ×
      Bool

local notation "input" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "m" => initialRightSiteArmCount D x v
local notation "signed[" j "]" => initialRightSiteSignedRail D x v j
local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (one) m j
local notation "enc[" j "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) tag[j]

local notation "rows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "embed" => D.presentation.field.complexEmbedding
local notation "K" => D.presentation.field.K
local notation "marks" => x.val.val.val.val.rightMarks v

end SymPlGH.Record.OriginalRightSiteDecoder
