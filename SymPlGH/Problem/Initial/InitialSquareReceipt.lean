module

public import SymPlGH.Problem.Initial.InitialSharedSignedSquare
public import SymPlGH.Problem.NativeRight.NativeRightCarryNumbers
public import SymPlGH.Problem.Entrance.EntrancePaidTemplateRows

/-!
# Read the original signed square from its two printed carry labels

A fixed pair of source-one labels determines the completed square
and both of its bank sources, with their original field factors.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted NativeSourceOneRoster
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.FramedProductData SymPlGH.TwoSorted.RightCarryLabel
open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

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
  (divides : phasePeriod ∣ period)

/-- Choose the completed square as a fixed table of the two
source-one letters. Geometry and vertex selection never change
its chosen bank labels. -/
def initialSignedSquareCompletion (l r : RightCarryLabel period phasePeriod)
    (p : l.power.val = 1) (q : r.power.val = 1) :
    EntranceCompletion DL DR (initialSharedSignedSquareState ML MR DL DR M C divides l r p q) :=
  Classical.choice (initialSharedSignedSquareState_nonempty_completion ML MR DL DR M C divides l r p q)

local notation "Carry" => RightCarryLabel period phasePeriod

abbrev OneCarry (period phasePeriod : ℕ) :=
  {tag : RightCarryLabel period phasePeriod // tag.power.val = 1}

def readOneCarry (period phasePeriod number : ℕ) : Option (OneCarry period phasePeriod) :=
  if live : number < Fintype.card (RightCarryLabel period phasePeriod) then
    let tag := rightCarryNumber.symm ⟨number,live⟩
    if one : tag.power.val = 1 then some ⟨tag,one⟩ else none
  else none

abbrev SquareKey := prodBitEncoding natBitEncoding natBitEncoding
abbrev InitialSquareReceipt.Names := listBitEncoding templateSocketBits
open InitialSquareReceipt
abbrev InitialSquareReceipt.Ports := prodBitEncoding (prodBitEncoding Names Names) Names

/-- The bit encoding shared with the paid receipt emitter. -/
abbrev initialSquareReceiptBits {l r : ℕ} (P : Presentation l r) : BitEncoding (PaidEntranceReceipt P) :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding (localCouponBits P) Ports) (paidEntranceFieldBits P))
    SquareKey

def squareReceiptAt (label : ℕ × ℕ) : Option (PaidEntranceReceipt D.presentation) := do
  let left ← readOneCarry period phasePeriod label.1
  let right ← readOneCarry period phasePeriod label.2
  pure ((initialSignedSquareCompletion ML MR DL DR M C divides left.val right.val left.prop
      right.prop).paidTemplateReceipt)

/-- The two actual carry numbers choose the same square and
bank labels as the measured original square. -/
def initialSquareReceiptProgram :
    Program (ℕ × ℕ) (Option (PaidEntranceReceipt D.presentation))
      SquareKey (optionBitEncoding (initialSquareReceiptBits D.presentation)) :=
  let nums := List.range (Fintype.card (RightCarryLabel period phasePeriod))
  fixedFiniteValueTableProgram SquareKey (optionBitEncoding (initialSquareReceiptBits D.presentation))
    (nums.product nums) (squareReceiptAt ML MR DL DR M C divides) none

end SymPlGH.Record
