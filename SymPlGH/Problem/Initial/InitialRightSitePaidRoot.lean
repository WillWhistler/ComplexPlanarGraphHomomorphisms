module

public import SymPlGH.Problem.Initial.InitialRightSiteDecoder
public import SymPlGH.Problem.NativeRight.NativeRightNamedMateCup
public import SymPlGH.Problem.NativePacket.NativePacketSuffixUnit
public import SymPlGH.Problem.NativePacket.NativePacketCutAssociation
public import SymPlGH.Core.Native.NativeSameClassProduct

/-!
# The original marked right root with its exposed old inlet

Place the genuine old cup beside the original mark point and feed
its return and the field into the decoder. The occupied root
coefficients give the original right moment on the host colour.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.OriginalRightSiteDecoder

open SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.RightCarryLabel SymPlGH.TwoSorted.NativePacketCut
open scoped Classical Matrix Kronecker

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {divides : phasePeriod ∣ period} {twoPower : ∃ a : ℕ, phasePeriod = 2^a}
  {x : FieldedNonzeroConnectedInput D.residuePalette}
  {v : Fin x.val.val.val.val.graph.val.rightVertices}
  (D₀ : OriginalRightSiteDecoder DL DR C divides twoPower x v)

local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "old" => endsAt divides twoPower (one) (initialRightSiteArmCount D x v)
set_option quotPrecheck false in
local notation "back" => (endsAt divides twoPower (one) (initialRightSiteArmCount D x v)).mate
set_option quotPrecheck false in
local notation "A" => (C.packetAt DL.control old).val.cut
set_option quotPrecheck false in
local notation "B" => (C.packetAt DL.control back).val.cut
local notation "E" => NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding
local notation "K" => D.presentation.field.K
local notation "H" => DR.control.hostPacketCut
local notation "embed" => D.presentation.field.complexEmbedding
local notation "f" => D.presentation.rightFields.get (initialRightSiteMark D x v)
local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "Fine" => FieldReaderClass fineRows
set_option quotPrecheck false in
local notation
    "Field" => FieldReaderClass (rightRequestedRows DR.control.conjugate f (back).finish.val (back).start.val)

def InitialRightSitePaidRoot.siteCup :
    (E).PaidMap ((A).tensor B)
      (Matrix.of fun (j,k) (_ : Unit) => (1 : Matrix Fine Fine ℂ) j k) where
  placed := (C.paidNamedRightCup old).placed
  scale := (C.paidNamedRightCup old).scale
  read := by
    simp only [(C.packetAt DL.control old).property,(C.packetAt DL.control back).property]
    exact (C.paidNamedRightCup old).read
open InitialRightSitePaidRoot

def inputState := (((siteCup (DL := DL) (DR := DR) (C := C) (divides := divides)
    (twoPower := twoPower) (x := x) (v := v)).tensor D₀.paidFieldMark).removeEmptyInputRight).associateOutputRight

def hostRead_initialRightSitePaidRoot := (PaidMap.identity A).tensor D₀.fringe.paid

/-- The paid cup, original field point and decoder yield one
original old output and one original neutral host colour. -/
def paidRightRoot := (inputState D₀).series (hostRead_initialRightSitePaidRoot D₀)

end SymPlGH.Record.OriginalRightSiteDecoder
