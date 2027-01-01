module

public import SymPlGH.Problem.Native.NativeFoldedDecoderLetters
public import SymPlGH.Problem.Entrance.EntrancePaidVacuumTemplate

/-!
# Select the exact folded decoder from the fixed numerical bank

The input is the hub shore and the gathered current's bank number,
when that current exists. Each receipt keeps the original decoder
coupon and its exact field factor. A nullary receipt uses the empty
word instead of a new packet letter.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFoldedDecoder

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece
open SymPlGH.TwoSorted.NativeBankShoreData SymPlGH.TwoSorted.NativeFringeEntry
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ}

/-- The letter number for a nonempty decoder, its original
graph and ordered ports, and its multiplier in the fixed field. -/
abbrev Receipt (P : Presentation l r) := Option ℕ × (LocalCoupon P × P.field.K)

/-- The bit encoding of `Receipt P`. -/
abbrev receiptBits (P : Presentation l r) : BitEncoding (Receipt P) :=
  prodBitEncoding (optionBitEncoding natBitEncoding) (prodBitEncoding (localCouponBits P)
    (PlanarHom.Complexity.numberFieldEncoding P.field.planarHomBasis).toFinEncoding)

/-- A decoder key: a side and an optional number. -/
abbrev Key := Bool × Option ℕ

/-- The bit encoding of `Key`. -/
abbrev keyBits : BitEncoding Key := prodBitEncoding boolBitEncoding (optionBitEncoding natBitEncoding)

variable {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)

/-- Record the actual paid table of one placed decoder. -/
def receipt {side : Bool} {control : CheckerboardEncoderControl R side (if side then rc else lc) embed}
    (letter : Option ℕ) (decoder : NativeFringeEntry sources one control) : Receipt P :=
  (letter,(readCoupon decoder.placement.paid.placed.gadget,decoder.placement.paid.scale))

/-- The empty left entry. -/
def emptyLeft : NativeFringeEntry sources one left.control :=
  groupList left.control right.control left.control []

/-- The empty right entry. -/
def emptyRight : NativeFringeEntry sources one right.control :=
  groupList left.control right.control right.control []

/-- The left receipt of a vacuum. -/
def leftReceipt (offset : ℕ) {x : left.Label} (T : left.InverseBankVacuum right.control x (sources one)) :
    Receipt P :=
  receipt (some (leftLetterNumber left offset T.inverse)) (leftFoldedBirth left right T)

/-- The right receipt of a vacuum. -/
def rightReceipt (offset : ℕ) {x : right.Label}
    (T : right.InverseBankVacuum left.control x ((sources one).mirrorSource left.control)) : Receipt P :=
  receipt (some (rightLetterNumber left right offset T.inverse)) (rightFoldedBirth left right T)

def leftChosen (x : left.Label) : left.InverseBankVacuum right.control x (sources one) :=
  Classical.choice (left.exists_inverseBankVacuum right.control x (sources one))

def rightChosen (x : right.Label) :
    right.InverseBankVacuum left.control x ((sources one).mirrorSource left.control) :=
  Classical.choice (right.exists_inverseBankVacuum left.control x ((sources one).mirrorSource left.control))

def menuValue (offset : ℕ) : Key → Option (Receipt P)
  | (false,none) => some (receipt none (emptyLeft (sources := sources) (one := one) left right))
  | (true,none) => some (receipt none (emptyRight (sources := sources) (one := one) left right))
  | (false,some n) =>
    if h : n < Nat.card left.Label then
      some (leftReceipt left right offset
        (leftChosen (sources := sources) (one := one) left right ((ActualCurrentBank.numbering left.finiteHost).symm
            ⟨n, h⟩)))
    else none
  | (true,some n) =>
    if h : n < Nat.card right.Label then
      some (rightReceipt left right offset
        (rightChosen (sources := sources) (one := one)
            left right ((ActualCurrentBank.numbering right.finiteHost).symm ⟨n, h⟩)))
    else none

/-- Both original shore tables, each with its constant row. -/
def menuKeys : List Key :=
  ((none :: (List.range (Nat.card left.Label)).map some).map (false,·)) ++
  ((none :: (List.range (Nat.card right.Label)).map some).map (true,·))

/-- The fixed decoded rows are constants in the TM2 program. An
out-of-bank numerical address returns no receipt. -/
def menuProgram (offset : ℕ) : Program Key (Option (Receipt P)) keyBits (optionBitEncoding (receiptBits P)) :=
  fixedFiniteValueTableProgram keyBits (optionBitEncoding (receiptBits P))
    (menuKeys left right) (menuValue (sources := sources) (one := one) left right offset) none

local notation "Menu" => menuProgram (sources := sources) (one := one) left right
local notation "LeftEmpty" => emptyLeft (sources := sources) (one := one) left right
local notation "RightEmpty" => emptyRight (sources := sources) (one := one) left right

end SymPlGH.TwoSorted.NativeFoldedDecoder
