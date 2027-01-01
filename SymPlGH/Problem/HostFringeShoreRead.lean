module

public import SymPlGH.Problem.Initial.InitialDegreeTwoHostRoster
public import SymPlGH.Core.Native.NativeFringeReplayProgram
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Statement.ExplicitSigmaFinRowsNumeric

/-!
# Read fringe shores from the numbered host roster

The original host keeps separate names for physical corner
sockets and forwarded decoder handles. Only a decoder handle
selects a shore entry, and its numeral remains unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev Address := prodBitEncoding B N
private abbrev Slot := sumBitEncoding checkerboardSocketPairBits N
private abbrev Word := listBitEncoding Slot
private abbrev Tags := listBitEncoding B
private abbrev Values := listBitEncoding Address
private abbrev Table := prodBitEncoding Word Values
private abbrev Input := prodBitEncoding Tags Word

private def readFringe :
    Program ((List DegreeTwoHostSlot × FringeWord) × DegreeTwoHostSlot) (Option (Bool × ℕ))
      (prodBitEncoding Table Slot) (optionBitEncoding Address) :=
  (firstOptionalValueForKey Slot Address).comp (swapProduct Table Slot)

end SymPlGH.Record
