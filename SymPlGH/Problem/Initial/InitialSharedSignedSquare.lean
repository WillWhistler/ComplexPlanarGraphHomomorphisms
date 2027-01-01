module

public import SymPlGH.Problem.Native.NativeEntranceCapCompletion
public import SymPlGH.Problem.Native.NativeEncodedOuterCapRead
public import SymPlGH.Problem.Initial.InitialMixedSourceRoster
public import SymPlGH.Problem.Initial.InitialEncodedSignedSquareCap

/-!
# Pay the central original square in the common signed alphabet

Both original labels have their actual fundamental degree and
their original physical shores. The cap keeps their own encoded
reads and the exact field payments of those reads.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope FramedProductData
open SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.RightCarryLabel
open scoped Classical Matrix BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {LM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {QM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData LM) (MR : NativeBankShoreData QM)
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (M : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (a b : RightCarryLabel period phasePeriod)
  (powerLeft : a.power.val = 1) (powerRight : b.power.val = 1)

local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "original" => initialMixedOriginalSegment ML MR DL DR M C divides
local notation "left" => (roster).encoding (.inl a)
local notation "right" => (roster).encoding (.inr b)
local notation "polarity" => (fun _ : Fin 1 => -((2 : ℕ) : D.residuePalette.PortCurrent))

include powerLeft in
theorem left_current : ((original) (.inl a)).currents = polarity := by
  funext i
  change (-((2*a.power.val : ℕ) : D.transpose.residuePalette.PortCurrent)).swap = _
  rw [powerLeft]
  rfl

include powerRight in
theorem right_current : ((original) (.inr b)).currents = polarity := by
  funext i
  change -((2*b.power.val : ℕ) : D.residuePalette.PortCurrent) = _
  rw [powerRight]

/-- The original negative edge including both actual common
encoded arm updates. The two-edge square graph is unchanged. -/
def initialSharedSignedSquare :=
  let inlet := (left).read.tensor (right).read
  let hLeft := left_current ML MR DL DR M C divides a powerLeft
  let hRight := right_current ML MR DL DR M C divides b powerRight
  let cap := (initialSignedSquareCap D.residuePalette).castWordsAndCurrents rfl rfl
    (congrArg₂ Fin.append hLeft.symm hRight.symm) rfl
  inlet.finishWithOuterCap cap

local notation "oldL" => ((original) (.inl a)).packet.cut
local notation "oldR" => ((original) (.inr b)).packet.cut
local notation "embed" => D.presentation.field.complexEmbedding
local notation "cap" => (initialSignedSquareCap D.residuePalette).castWordsAndCurrents rfl rfl
  (congrArg₂ Fin.append (left_current ML MR DL DR M C divides a powerLeft).symm
    (right_current ML MR DL DR M C divides b powerRight).symm) rfl

/-- Raw occupied coordinates of the actual original square.
Its two chart lengths belong to the old, unpadded packets. -/
def initialSharedSignedSquareOccupied :=
  NativePacketCut.occupiedOuterCap ((oldL).tensor (oldR)) (cap)

local notation "rawPair" => NativeOriginalSegment.Index ((original) (.inl a)) ×
  NativeOriginalSegment.Index ((original) (.inr b))

local notation "signedInput" => ((left).encoded).successive DL.control DR.control (right).encoded
local notation "signedPaid" => initialSharedSignedSquare ML MR DL DR M C divides a b powerLeft powerRight
local notation "atOne" => nativeSourceOne (phasePeriod := phasePeriod) C.large

/-- The original signed square is a filled cap in the genuine
dual of the concatenation of its two actual source-one inputs. -/
def initialSharedSignedSquareState : NativeSourceOneRoster.EntranceState (C.source DL.control) (atOne) :=
  NativeSourceOneRoster.EntranceState.ofPaidCap (signedInput) (signedPaid)

local notation "capState" => initialSharedSignedSquareState ML MR DL DR M C divides a b powerLeft powerRight

/-- Both actual occupied vacuum sources complete the original
signed square on the same whole source-one packet. -/
theorem initialSharedSignedSquareState_nonempty_completion :
    Nonempty (NativeSourceOneRoster.EntranceCompletion DL DR (capState)) :=
  (capState).nonempty_completion DL DR

end SymPlGH.Record
