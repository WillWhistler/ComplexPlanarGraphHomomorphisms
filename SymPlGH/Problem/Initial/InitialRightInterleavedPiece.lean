module

public import SymPlGH.Problem.Initial.InitialRightInterleavedSite
public import SymPlGH.Problem.NativeRight.NativeRightInterleavedPortPositions
public import SymPlGH.Problem.NativeSeam.NativeSeamPieceReindex

/-!
# The original right site as one ordered marked piece

The complete marked graph uses the same printed per-arm lane
numbers as the signed word, including both original host rails.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.OriginalRightSiteDecoder

open SymPlGH.TwoSorted FieldReaderCycle MarkedRectangularOperator NativeOrderedRailPiece
open scoped Classical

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
local notation "positive" => initialRightSiteArmCount_pos D x v
local notation "B" => C.interleavedFullRightBody DL DR divides twoPower (one) m positive
local notation
    "Slots" => FramedProductData.RightEntranceCarriers.InterleavedRightSitePort DL DR C divides twoPower (one) m
local notation "positions" => C.interleavedRightSitePortPosition DL DR divides twoPower (one) m positive

/-- The side of each slot. -/
abbrev interleavedPieceSides : Slots → Bool := (B).word ∘ positions

/-- The contour order of the right interleaved piece. -/
def contourOrder : Fin (0+(B).arity) ≃ Slots :=
  (finCongr (Nat.zero_add (B).arity)).trans (positions).symm

set_option quotPrecheck false in
local notation "order" => contourOrder (DL := DL) (DR := DR) (C := C)
  (divides := divides) (twoPower := twoPower) (x := x) (v := v)
set_option quotPrecheck false in
local notation "side" => interleavedPieceSides (DL := DL) (DR := DR) (C := C)
  (divides := divides) (twoPower := twoPower) (x := x) (v := v)

theorem InitialRightInterleavedPiece.outputContour :
    operatorContour Fin.elim0 (B).word = side ∘ order := by
  funext i
  let j := Fin.cast (Nat.zero_add (B).arity) i
  have done : Fin.natAdd 0 j = i := Fin.ext (Nat.zero_add i.val)
  nth_rw 1 [← done]
  change (Fin.append ((Fin.elim0 : Fin 0 → Bool) ∘ Fin.rev) (B).word) (Fin.natAdd 0 j) =
    (B).word (positions ((positions).symm j))
  rw [Fin.append_right,Equiv.apply_symm_apply]
open InitialRightInterleavedPiece

include F in
/-- All original fine socket names index the actual placed site. -/
def originalRightInterleavedPiece : NativeOrderedRailPiece D.residuePalette Slots side :=
  nameSockets F.originalRightInterleavedState.gadget order outputContour

end SymPlGH.Record.OriginalRightSiteDecoder
