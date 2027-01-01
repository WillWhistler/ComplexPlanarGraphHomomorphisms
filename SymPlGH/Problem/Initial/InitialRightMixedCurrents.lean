module

public import SymPlGH.Problem.Initial.InitialRightMixedSitePlacement

/-!
# The marked currents of the original right source and host sockets

The right boundary reads the exact current of each signed source-one
lane. The physical primal and dual host lanes use the unchanged left
currents +1 and -1 on their own actual marked sockets.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record.OriginalRightSiteDecoder

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle NativeSourceOneRoster EntranceCompletion
open SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical Matrix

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
  (F : OriginalRightSiteDecoder DL DR C divides twoPower x v)

local notation "m" => initialRightSiteArmCount D x v
local notation "old" => F.originalRightInterleavedPiece
local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "positive" => initialRightSiteArmCount_pos D x v
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (one) m j
local notation "enc[" j "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) tag[j]
local notation "Slots" => InterleavedRightSitePort DL DR C divides twoPower (one) m

local notation "body" => C.interleavedFullRightBody DL DR divides twoPower (one) m positive
local notation "atPort" => C.interleavedRightSitePortPosition DL DR divides twoPower (one) m positive

end SymPlGH.Record.OriginalRightSiteDecoder
