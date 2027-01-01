module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanCommands
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanFoldRead

/-!
# Start the fan fold at the actual numbered grouped output

The input word is the emitted paid group tape and the initial
registry is the shared cut registry. The root contour and local
order rows are those read at the selected chronological cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

private abbrev N := natBitEncoding
private abbrev Names := listBitEncoding N
private abbrev Step := fieldedCheckerboardStepBits
private abbrev Clock := prodBitEncoding Step (prodBitEncoding rootRosterBits N)
private abbrev Group := blackBigonProjectedReplayOutputBits
private abbrev Visits := listBitEncoding (prodBitEncoding N N)
private abbrev Output := blackBigonStackReplayOutputBits
private abbrev OldPaths := prodBitEncoding Names decoderStripPathsBits
private abbrev Order := listBitEncoding boolBitEncoding
private abbrev Orders := prodBitEncoding (listBitEncoding Order) (listBitEncoding Order)
private abbrev Current := prodBitEncoding Clock (prodBitEncoding Output (prodBitEncoding OldPaths Orders))
private abbrev Input := prodBitEncoding unaryNatBitEncoding Current

attribute [local irreducible] blackBigonStackFanCommandsProgram blackBigonStackFanFoldProgram

end SymPlGH.Record
