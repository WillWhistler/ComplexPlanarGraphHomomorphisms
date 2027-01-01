module

public import SymPlGH.Problem.Degree.DegreeTwoSavedNativeCorners
public import SymPlGH.Problem.Degree.DegreeTwoWrappedWord
public import SymPlGH.Problem.SavedHostAddressedPacket
public import SymPlGH.Problem.Placed.PlacedCopyFanFold
public import SymPlGH.Problem.ArchivedHostStripPackets

/-!
# Read the saved middle from the emitted endpoint registry

The new archive owner compiles on the extended endpoint table.
Both kinds of COPY leg use that one word and one occupied flow,
and all filled rows read the addresses printed by the paid move.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r n cuts : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {old : WordDag ℕ n} {start : BlackBigonStackFanCarry}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)
  {initial : ℕ → NativeArchivedHostStrip old (fun a => (letter a).cutPorts) sources one}

attribute [local irreducible] degreeTwoSavedCornerReplayProgram degreeTwoSavedWordReplayProgram
  degreeTwoDecoderFanProgram degreeTwoSavedCornerFanProgram NativeSourceOneSegment.tape

end SymPlGH.Record
