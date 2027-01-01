module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardReplayProgram
public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoWordReplay
public import SymPlGH.Problem.Initial.InitialDecoratedRootContour
public import SymPlGH.Problem.Initial.InitialDecoderWordTable

/-!
# Read the original recipe for the chronological checkerboard replay

The connected solver starts with the original printed root contours,
signed edges and host slots. Every field decoder is written once at
its original site address in the initial word table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

/-- The entrance data of the replay. -/
abbrev CheckerboardReplayEntrance :=
  (List (List DecoratedRootSlot) × List CheckerboardSocketPair) ×
    (List (List DegreeTwoHostSlot) × AddressedWord)

abbrev FramedCheckerboardReplayEntrance.Root := listBitEncoding physicalRootPortBits
open FramedCheckerboardReplayEntrance
abbrev FramedCheckerboardReplayEntrance.Signed := listBitEncoding checkerboardSocketPairBits
abbrev FramedCheckerboardReplayEntrance.Host := listBitEncoding (sumBitEncoding checkerboardSocketPairBits natBitEncoding)

/-- The bit encoding of `CheckerboardReplayEntrance`. -/
abbrev checkerboardReplayEntranceBits : BitEncoding CheckerboardReplayEntrance :=
  prodBitEncoding (prodBitEncoding (listBitEncoding Root) Signed)
    (prodBitEncoding (listBitEncoding Host) addressedWordBits)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_framedCheckerboardReplayEntrance := FieldedNonzeroConnectedInput D.residuePalette
abbrev I_framedCheckerboardReplayEntrance := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev graph (x : Input_framedCheckerboardReplayEntrance D) := x.val.val.val.val.graph
private abbrev owners (x : Input_framedCheckerboardReplayEntrance D) := ((fieldedCheckerboardInitialRosterProgram D.residuePalette).run x).2.2

/-- Forget the two proof-only refinements without changing the
input word read by the chronological trace. -/
def fieldedNonzeroConnectedEdgefulProgram (S : ResiduePalette P) :
    Program (FieldedNonzeroConnectedInput S) (FieldedEvenEdgefulInput S)
      (fieldedNonzeroConnectedInputBits S) (fieldedEvenEdgefulInputBits S) :=
  (Program.eraseSubtype (fieldedEvenEdgefulInputBits S) _).comp
    (Program.eraseSubtype (fieldedEvenConnectedInputBits S) _)

/-- Write the signed and host addresses from the same original
clock as the root contours and the field packet table. -/
def framedCheckerboardReplayEntranceProgram :
    Program (Input_framedCheckerboardReplayEntrance D) CheckerboardReplayEntrance (I_framedCheckerboardReplayEntrance D) checkerboardReplayEntranceBits := by
  let hosts := prodBitEncoding Signed (listBitEncoding Signed)
  let ownerBits := prodBitEncoding Signed hosts
  let root := listBitEncoding (checkerboardInitialRootBits D.presentation)
  let roster := (projectSecond (prodBitEncoding root root) ownerBits).comp
    ((projectSecond fieldedCheckerboardInitialRowsBits (checkerboardInitialRosterBits D.presentation)).comp
      (fieldedCheckerboardInitialRosterProgram D.residuePalette))
  let signed := (projectFirst Signed hosts).comp roster
  let hostRows := (consFramedList Signed).comp ((projectSecond Signed hosts).comp roster)
  let mark := mapFramedList (sumInl checkerboardSocketPairBits natBitEncoding)
  let host := (mapFramedList mark).comp hostRows
  exact ((fieldedInitialDecoratedRootContourProgram D.residuePalette).fanout signed).fanout
    (host.fanout (framedInitialDecoderPacketWordProgram D))

attribute [local irreducible] fieldedCheckerboardInitialRosterProgram
  fieldedInitialDecoratedRootContourProgram framedInitialDecoderPacketWordProgram

end SymPlGH.Record
