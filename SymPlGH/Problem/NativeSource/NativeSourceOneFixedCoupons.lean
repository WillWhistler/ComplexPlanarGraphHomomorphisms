module

public import SymPlGH.Problem.Native.NativeRosterComparisonCompletion
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteCouponMenu

/-!
# The literal fixed coupons at the source-one entrance

A fixed coupon retains the paid rectangle at its original typed
cuts. Its placement reads the original marked graph and ports.
Encoding and bending produce the filled state used by the same
two readers as the inserted segment comparisons.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.CopyPartition SymPlGH.TwoSorted.NativeBankShoreData
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {U : Type} {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {N : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData N}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}

/-- A fixed original rectangle with its two exact input and
output incidences in the source-one segment roster. -/
structure FixedCoupon (original : Kind → NativeOriginalSegment source) (kind : Slot → Kind) where
  input : Slot
  output : Slot
  value : Matrix (original (kind output)).Index (original (kind input)).Index ℂ
  payment : (original (kind input)).packet.cut.PaidMap (original (kind output)).packet.cut value

/-- The original marked input and the original ordered contour
are the printed local graph of a fixed coupon. -/
def FixedCoupon.localCoupon (C : FixedCoupon original kind) : LocalCoupon P :=
  readCoupon C.payment.placed.gadget

/-- One filled coupon in the fixed entrance list. Its state uses
the actual signed word, occupied chart and original field payment. -/
structure EntranceState (source : U → PlacedCheckerboardSource R false true lc rc embed) (one : U) where
  arity : ℕ
  word : Fin arity → Bool
  currents : Fin arity → R.PortCurrent
  Index : Type
  [finiteIndex : Fintype Index]
  [decidableIndex : DecidableEq Index]
  packet : NativeMarkedSourcePacket source one one word currents Index
  value : Index → ℂ
  state : (NativePacketCut.empty R embed).PaidMap packet.cut (Matrix.of fun x (_ : Unit) => value x)

attribute [instance] EntranceState.finiteIndex EntranceState.decidableIndex

variable (roster : NativeSourceOneRoster DL DR one original kind)

/-- The original rectangle lies between precisely its printed
cut encodings. Bending keeps the output followed by the
reversed signed input. -/
def fixedState (C : FixedCoupon original kind) : EntranceState source one := by
  let E := roster.encoding C.input
  let F := roster.encoding C.output
  let paid := E.encodeCoupon F C.payment
  exact ⟨F.arity+E.arity,Fin.append F.word (E.word ∘ Fin.rev),
    Fin.append F.currents (fun j => -E.currents j.rev), F.Index × E.Index,
    F.encoded.successive DL.control DR.control E.encoded.dual,
    (fun p => (F.inclusion * (C.value * E.inclusionᴴ)) p.1 p.2),paid.bend⟩

/-- An inserted comparison uses its actual paid bend at the two
specified incidences. This applies to each self-comparison. -/
def comparisonState (i j : Slot) (same : kind i = kind j) : EntranceState source one := by
  let E := roster.encoding i
  let F := (roster.comparison i j same).1
  exact ⟨F.arity+E.arity,Fin.append F.word (E.word ∘ Fin.rev),
    Fin.append F.currents (fun k => -E.currents k.rev),F.Index × E.Index,
    roster.comparisonPacket i j same,(fun p => (F.inclusion * E.inclusionᴴ) p.1 p.2),
    roster.bentComparison i j same⟩

variable (DL DR)

local notation "Id" => (1 : Matrix I I ℂ)
local notation "LAtom" => Fin L.split.blockCount
local notation "RAtom" => Fin N.split.blockCount
local notation "left[" x "]" => SelectedBankPacket.onLeft (source := source) (one := one)
  (DL.selectedBankPacket DR.control x (source one))
local notation "right[" x "]" => SelectedBankPacket.onRight (source := source) (one := one)
  (DR.selectedBankPacket DL.control x (PlacedCheckerboardSource.mirrorSource (source one) DL.control))

set_option genInjectivity false in
set_option maxHeartbeats 300000 in
/-- A fixed menu entry retains its selected paid owner and both
actual vacuum labels. Its laws are for the whole two passages
of the entry's literal bent state. -/
structure EntranceCompletion (C : EntranceState source one) where
  rightLabel : DR.Label
  leftLabel : DL.Label
  matrix : Matrix C.Index (RAtom × LAtom) ℂ
  owner : ((right[rightLabel]).cut.tensor (left[leftLabel]).cut).PaidMap C.packet.cut matrix
  restores : matrix *ᵥ (fun (b,a) => (Pi.single DR.root 1 : RAtom → ℂ) b *
      (Pi.single DL.root 1 : LAtom → ℂ) a) = C.value
  leftNatural : C.packet.left.operator * (Id ⊗ₖ matrix) = (matrix ⊗ₖ Id) *
    successiveCarrierPassage (right[rightLabel]).left.operator (left[leftLabel]).left.operator
  rightNatural : C.packet.right.operator * (Id ⊗ₖ matrix) = (matrix ⊗ₖ Id) *
    successiveCarrierPassage (right[rightLabel]).right.operator (left[leftLabel]).right.operator

/-- The fixed menu can choose one pair of the two actual readers
for each literal state. This includes the zero coupon. -/
theorem EntranceState.nonempty_completion (C : EntranceState source one) : Nonempty (EntranceCompletion DL DR C) := by
  obtain ⟨j,i,T,⟨owner⟩,restores,leftNat,rightNat⟩ :=
    DL.exists_packetJointCompletion DR C.packet C.state
  exact ⟨⟨j,i,T,owner,restores,leftNat,rightNat⟩⟩

end SymPlGH.TwoSorted.NativeSourceOneRoster
