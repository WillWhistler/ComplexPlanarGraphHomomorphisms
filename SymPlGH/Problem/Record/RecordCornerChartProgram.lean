module

public import SymPlGH.Problem.Record.RecordAddressedCornerScan

/-!
# A source-paid scan in an arbitrary corner chart order

The physical address list determines the visit order. The original pins
stay as the suffix of the current pin list. Each successful step adds one
letter to the output and one pin to the state, with a linear bit budget.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement

variable {Local Leaf Unary Binary D : Type} {slots : ℕ}
variable [DecidableEq D] [DecidableEq Local]
variable [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option D)
variable (F : ExactFieldPresentation) (valueBits : BitEncoding D) (localBits : BitEncoding Local)
variable (leafBits : BitEncoding Leaf) (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)
variable {width : ℕ} (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K)
variable (alphabet : List D)

local notation "Instruction" => FixedRecordInstruction Local Leaf Unary Binary
local notation "ContextBits" => listBitEncoding (fixedRecordInstructionBits localBits leafBits unaryBits binaryBits)
local notation "PinsBits" => listBitEncoding (cornerPinBits valueBits)
local notation "Supported" => cornerPinsSupportedProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root
local notation "Pick" => firstExtendibleCornerLetterProgram decode F valueBits localBits leafBits unaryBits binaryBits
  tables root alphabet

variable [Fintype D]

/-- In the supplied chart order, return a supported letter word extending the original pins. -/
def cornerChartWitnessProgram (fallback : D) : Program
    ((List Instruction × List (CornerPin D)) × List CornerAddress) (Option (List D))
    (prodBitEncoding (prodBitEncoding ContextBits PinsBits) (listBitEncoding cornerAddressBits))
    (optionBitEncoding (listBitEncoding valueBits)) :=
  addressedCornerScanProgram valueBits ContextBits (Supported) (Pick) fallback

/-- The literal greedy scan with the final support test, including an empty chart. -/
def cornerChartSearch (tokens : List Instruction) (pins : List (CornerPin D)) :
    List CornerAddress → Option (List D)
  | [] => if (cornerPinsSupportedProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root).run
      (tokens, pins) then some [] else none
  | address :: rest =>
      ((firstExtendibleCornerLetterProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root
        alphabet).run ((tokens, pins), address)).bind fun d =>
        (cornerChartSearch tokens (address.pin d :: pins) rest).map (d :: ·)

/-- The corner chart witness program computes the corner chart search. -/
theorem cornerChartWitnessProgram_run (fallback : D) (tokens : List Instruction)
    (pins : List (CornerPin D)) (chart : List CornerAddress) :
    (cornerChartWitnessProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root alphabet
      fallback).run ((tokens, pins), chart) =
      cornerChartSearch decode F valueBits localBits leafBits unaryBits binaryBits tables root alphabet tokens pins chart := by
  rw [cornerChartWitnessProgram, addressedCornerScanProgram_run]
  induction chart generalizing pins with
  | nil => rfl
  | cons address rest ih =>
      simp only [addressedCornerSearch, cornerChartSearch, ih]

end SymPlGH.Record
