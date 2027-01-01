module

public import SymPlGH.Problem.BlackFace.BlackFacePublicExteriorRaw
public import SymPlGH.Problem.BlackFace.BlackFacePublicCheckerboard
public import SymPlGH.Problem.BlackFace.BlackFaceProductProgram
public import SymPlGH.Problem.ReaderStencilMenu
public import SymPlGH.Complexity.Structured.SumTwoWay

/-!
# The host trees of the marked graph's reader forest

The marked graph gives the complete black face roster in the computed
rotation. A fixed local leaf writer supplies each original dart's
coupon tag and ordered reader slots. The closed product
printer inserts the internal products and the last trace of every face.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {Local Leaf Unary Binary : Type} {slots d : ℕ}
variable (trace : Unary) (product : Binary)

local notation "Tag" => RecordStencilTag Leaf Unary Binary
local notation "Letter" => AddressedFaceStencil Leaf
local notation "Tagged" => AddressedFaceStencil Tag

variable (leafBits : BitEncoding Leaf) (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)

local notation "JoinBits" => sumBitEncoding unaryBits binaryBits
local notation "TagBits" => sumBitEncoding leafBits JoinBits
local notation "LetterBits" => addressedFaceStencilBits leafBits
local notation "TaggedBits" => addressedFaceStencilBits TagBits

variable {decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option (Fin d)}
variable (menu : ReaderStencilMenu decode)

variable {l r : ℕ} (P : Presentation l r)
variable (atDart : Program (FieldedInput P × ℕ) (AddressedFaceStencil Leaf)
  (prodBitEncoding (fieldedInputBits P) natBitEncoding) (addressedFaceStencilBits leafBits))

end SymPlGH.Record
