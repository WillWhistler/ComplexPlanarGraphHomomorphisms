module

public import SymPlGH.Problem.Folded.FoldedVacuumSourceSweep
public import SymPlGH.Problem.Rational.RationalVacuumRoute
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Transport the complete roster of a measured folded interior

The original source number locates its path on the common addressed
old word tape. Each occupied entry survives in the measured graft
order with its original names and its transported bank label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeSourceOneSegment

/-- Each source's measured traversal direction and crossed handles. -/
abbrev FoldedVacuumPath := Bool × List ℕ

/-- The common tape and the path table indexed by original source number. -/
abbrev FoldedVacuumPaths := AddressedWord × List FoldedVacuumPath

abbrev N_foldedInteriorTransportedRoster := natBitEncoding
abbrev B_foldedInteriorTransportedRoster := boolBitEncoding
abbrev FoldedInteriorTransportedRoster.Names := listBitEncoding N_foldedInteriorTransportedRoster
open FoldedInteriorTransportedRoster
abbrev Path_foldedInteriorTransportedRoster := prodBitEncoding B_foldedInteriorTransportedRoster Names
abbrev FoldedInteriorTransportedRoster.Paths := listBitEncoding Path_foldedInteriorTransportedRoster
abbrev Context_foldedInteriorTransportedRoster := prodBitEncoding addressedWordBits Paths
abbrev Source_foldedInteriorTransportedRoster := foldedVacuumSourceBits
abbrev FoldedInteriorTransportedRoster.Moved := optionBitEncoding Source_foldedInteriorTransportedRoster
abbrev FoldedInteriorTransportedRoster.Roster := listBitEncoding Source_foldedInteriorTransportedRoster
abbrev FoldedInteriorTransportedRoster.Result := optionBitEncoding Roster

/-- The bit encoding of `FoldedVacuumPaths`. -/
abbrev foldedVacuumPathsBits : BitEncoding FoldedVacuumPaths := Context_foldedInteriorTransportedRoster

/-- The common tape and the original source's measured route request. -/
abbrev FoldedRationalVacuumRoutes := AddressedWord × List RationalVacuumRouteInput

/-- The bit encoding of `FoldedRationalVacuumRoutes`. -/
abbrev foldedRationalVacuumRoutesBits : BitEncoding FoldedRationalVacuumRoutes :=
  prodBitEncoding addressedWordBits (listBitEncoding rationalVacuumRouteInputBits)

variable {l r cl cr : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)
  (leftNumber : left.Label ≃ Fin cl) (rightNumber : right.Label ≃ Fin cr)
  (leftRows : List (WordBlockRoute cl)) (leftDefault : WordBlockRoute cl)
  (rightRows : List (WordBlockRoute cr)) (rightDefault : WordBlockRoute cr)

local notation "ReadLeft" => foldedVacuumSourceSweepProgram (lc := lc) (rc := rc) left leftNumber leftRows leftDefault
local notation
    "ReadRight" => foldedVacuumSourceSweepProgram (lc := lc) (rc := rc) right rightNumber rightRows rightDefault

def addressedSourceProgram : Program (FoldedVacuumPaths × FoldedVacuumSource) (Option FoldedVacuumSource)
    (prodBitEncoding Context_foldedInteriorTransportedRoster Source_foldedInteriorTransportedRoster) Moved := by
  let slot := prodBitEncoding N_foldedInteriorTransportedRoster CurrentBanks.printedSlotBits
  let source := projectSecond Context_foldedInteriorTransportedRoster Source_foldedInteriorTransportedRoster
  let context := projectFirst Context_foldedInteriorTransportedRoster Source_foldedInteriorTransportedRoster
  let name := (projectFirst N_foldedInteriorTransportedRoster CurrentBanks.printedSlotBits).comp ((projectSecond N_foldedInteriorTransportedRoster slot).comp source)
  let cut := (selectOptionalFramedList Path_foldedInteriorTransportedRoster).comp (name.fanout ((projectSecond addressedWordBits Paths).comp context))
  let word := (projectFirst addressedWordBits Paths).comp context
  let carried := prodBitEncoding addressedWordBits Source_foldedInteriorTransportedRoster
  let path := projectFirst Path_foldedInteriorTransportedRoster carried
  let rest := projectSecond Path_foldedInteriorTransportedRoster carried
  let input := ((projectFirst B_foldedInteriorTransportedRoster Names).comp path).fanout
    (((projectFirst addressedWordBits Source_foldedInteriorTransportedRoster).comp rest).fanout ((projectSecond B_foldedInteriorTransportedRoster Names).comp path))
  let old := (projectSecond addressedWordBits Source_foldedInteriorTransportedRoster).comp rest
  let request := input.fanout old
  let sideRead := (projectFirst B_foldedInteriorTransportedRoster (optionBitEncoding N_foldedInteriorTransportedRoster)).comp
    ((projectSecond N_foldedInteriorTransportedRoster CurrentBanks.printedSlotBits).comp ((projectSecond N_foldedInteriorTransportedRoster slot).comp old))
  let move := (selectByBool Moved).comp (sideRead.fanout (((ReadRight).comp request).fanout ((ReadLeft).comp request)))
  let fetched := (mapOptionWithRetained move (false,[])).comp (cut.fanout (word.fanout source))
  let returned := prodBitEncoding Path_foldedInteriorTransportedRoster Moved
  let answer := mapOptionProgram (projectSecond Path_foldedInteriorTransportedRoster Moved) ((false,[]),none)
  exact (optionGetD Moved none).comp (answer.comp fetched)

attribute [local irreducible] foldedVacuumSourceSweepProgram foldedInteriorVacuumRosterProgram

abbrev OptionalRows_foldedInteriorTransportedRoster := listBitEncoding Moved

def finishRosterProgram : Program (List (Option FoldedVacuumSource))
    (Option (List FoldedVacuumSource)) OptionalRows_foldedInteriorTransportedRoster Result := by
  let all := allBoolFramedListProgram.comp (mapFramedList (optionIsSome Source_foldedInteriorTransportedRoster))
  let present := (optionSome Roster).comp (compactOptionFramedList Source_foldedInteriorTransportedRoster (0,0,false,none))
  exact (selectByBool Result).comp (all.fanout (present.fanout (constant OptionalRows_foldedInteriorTransportedRoster Result none)))

/-- Replay all old vacuum sources from the ordered measured body.
An absent source path or invalid bank key prevents issuance. -/
def foldedInteriorVacuumTransportProgram :
    Program (FoldedVacuumPaths × FoldedInteriorVacuumInput) (Option (List FoldedVacuumSource))
      (prodBitEncoding Context_foldedInteriorTransportedRoster foldedInteriorVacuumInputBits) Result := by
  let paths := projectFirst Context_foldedInteriorTransportedRoster foldedInteriorVacuumInputBits
  let source := foldedInteriorVacuumRosterProgram.comp (projectSecond Context_foldedInteriorTransportedRoster foldedInteriorVacuumInputBits)
  let move := retainedWordRow (addressedSourceProgram left right leftNumber rightNumber leftRows leftDefault rightRows
      rightDefault)
  exact finishRosterProgram.comp (move.comp (paths.fanout source))

private abbrev Chart := rationalVacuumRouteInputBits
private abbrev Charts := listBitEncoding Chart
private abbrev Measured := foldedRationalVacuumRoutesBits
abbrev Route_foldedInteriorTransportedRoster := listBitEncoding (prodBitEncoding N_foldedInteriorTransportedRoster B_foldedInteriorTransportedRoster)
private abbrev Request := prodBitEncoding Measured Source_foldedInteriorTransportedRoster
private abbrev Carry := prodBitEncoding addressedWordBits Source_foldedInteriorTransportedRoster

local notation
    "DirectLeft" => directedVacuumSourceSweepProgram (lc := lc) (rc := rc) left leftNumber leftRows leftDefault
local notation
    "DirectRight" => directedVacuumSourceSweepProgram (lc := lc) (rc := rc) right rightNumber rightRows rightDefault

attribute [local irreducible] rationalVacuumRouteProgram directedVacuumSourceSweepProgram

/-- The table is keyed by original source number. An empty route
and a missing route have different encodings. -/
abbrev FoldedDirectedVacuumRoutes := AddressedWord × List (List (ℕ × Bool))

/-- The bit encoding of `List (List (ℕ × Bool))`, as lists encoded by `Route`. -/
abbrev foldedDirectedVacuumRouteTableBits : BitEncoding (List (List (ℕ × Bool))) :=
  listBitEncoding Route_foldedInteriorTransportedRoster

/-- The bit encoding of `FoldedDirectedVacuumRoutes`, as pairs of `addressedWordBits` and
    `foldedDirectedVacuumRouteTableBits`. -/
abbrev foldedDirectedVacuumRoutesBits : BitEncoding FoldedDirectedVacuumRoutes :=
  prodBitEncoding addressedWordBits foldedDirectedVacuumRouteTableBits

private abbrev Direct := foldedDirectedVacuumRoutesBits
private abbrev Table := foldedDirectedVacuumRouteTableBits

end SymPlGH.Record
