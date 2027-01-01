module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldBank

/-!
# Recover the field payment from the stored folded receipt

The loop and decoder addresses are kept in the chronological
state. Its fixed bank key recovers the same placed coupon and
field unit that were used to write the decoder.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)

local notation "Menu" => NativeFoldedDecoder.menuProgram (sources := sources) (one := one) left right
local notation "Attach" => NativeFoldedDecoder.attachProgram (sources := sources) (one := one) left right
local notation "Read" => checkerboardOpenFoldBankProgram (sources := sources) (one := one) left right

/-- The bank reader has the same fixed menu as the attachment
writer. It does not need to retain the repeated numerical table. -/
def checkerboardOpenFoldReceiptReadProgram (offset : ℕ) :
    Program CheckerboardReplayOpenFoldReceipt (Option (NativeFoldedDecoder.Receipt P))
      checkerboardReplayOpenFoldReceiptBits (optionBitEncoding (NativeFoldedDecoder.receiptBits P)) :=
  (Menu offset).comp (projectSecond (prodBitEncoding natBitEncoding natBitEncoding) NativeFoldedDecoder.keyBits)

attribute [local irreducible] NativeFoldedDecoder.menuProgram checkerboardOpenFoldBankProgram
  checkerboardOpenFoldSuccessorProgram checkerboardOpenFoldStateProgram

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

end SymPlGH.Record
