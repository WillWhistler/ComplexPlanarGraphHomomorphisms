module

public import SymPlGH.Problem.Record.RecordStateBankBounds
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.FixedProgramTable
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import Mathlib.Tactic.Linarith

/-!
# Read compact witness frames at their original node addresses

Each instruction reads its indicated child frames at earlier table
addresses. A shared child occupies one row even when several local
witness joins use it. The printed scope pays for the arity bound.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

variable {Kind : Type} {d w : ℕ} (kindBits : BitEncoding Kind)

local notation "Frame" => RecordFrameCode d
local notation "FrameBits" => recordFrameCodeBits d
local notation "Address" => Fin w → ℕ
local notation "AddressBits" => finitePiBitEncoding (fun _ : Fin w => natBitEncoding)
local notation "Instruction" => Kind × Address
local notation "InstructionBits" => prodBitEncoding kindBits AddressBits
local notation "Tape" => List Frame
local notation "TapeBits" => listBitEncoding FrameBits
local notation "Markers" => listBitEncoding unitBitEncoding
local notation "Source" => List Unit × List Instruction
local notation "SourceBits" => prodBitEncoding Markers (listBitEncoding InstructionBits)
local notation "ChildrenBits" => finitePiBitEncoding (fun _ : Fin w => FrameBits)

variable (localFrame : Program (Kind × (Fin w → RecordFrameCode d)) (RecordFrameCode d)
  (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin w => recordFrameCodeBits d))) (recordFrameCodeBits d))

end SymPlGH.Record
