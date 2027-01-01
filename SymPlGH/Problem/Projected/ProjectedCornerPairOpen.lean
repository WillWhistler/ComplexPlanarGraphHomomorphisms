module

public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackTape
public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackRegistry

/-!
# Open two original flags on one addressed host tape

Each cut uses the registry printed by the previous cut, so a shared
old strip has the same word handle at both new segment addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.ProjectedHostCornerContext

abbrev N_projectedCornerPairOpen := natBitEncoding
abbrev ProjectedCornerPairOpen.Names := listBitEncoding N_projectedCornerPairOpen
open ProjectedCornerPairOpen
abbrev ProjectedCornerPairOpen.Tape := listBitEncoding projectedHostTokenBits
abbrev ProjectedCornerPairOpen.Mark := liveHostProjectorMarkBits
abbrev ProjectedCornerPairOpen.Marks := prodBitEncoding Mark Mark
abbrev ProjectedCornerPairOpen.Host := prodBitEncoding Tape Names
abbrev ProjectedCornerPairOpen.Visit := prodBitEncoding N_projectedCornerPairOpen N_projectedCornerPairOpen
abbrev ProjectedCornerPairOpen.Visits := listBitEncoding Visit
abbrev ProjectedCornerPairOpen.Stack := blackBigonStackTapeOutputBits
abbrev Input_projectedCornerPairOpen := prodBitEncoding Marks Host
abbrev ProjectedCornerPairOpen.Opens := prodBitEncoding Visits Visits
abbrev Output_projectedCornerPairOpen := prodBitEncoding Names (prodBitEncoding Tape Opens)

/-- The output of opening two flags on a host tape: the addresses, the opened tape and the two
    window lists. -/
abbrev ProjectedCornerPairOpenOutput := List ℕ × (List ProjectedHostToken × (List (ℕ × ℕ) × List (ℕ × ℕ)))

/-- The bit encoding of `ProjectedCornerPairOpenOutput`. -/
abbrev projectedCornerPairOpenOutputBits : BitEncoding ProjectedCornerPairOpenOutput := Output_projectedCornerPairOpen

/-- Both visit lists belong to the returned tape. In the second
opening their source addresses may include aliases from the first. -/
def projectedCornerPairOpenProgram :
    Program ((LiveHostProjectorMark × LiveHostProjectorMark) × (List ProjectedHostToken × List ℕ))
      (Option ProjectedCornerPairOpenOutput) Input_projectedCornerPairOpen (optionBitEncoding Output_projectedCornerPairOpen) := by
  let marks := projectFirst Marks Host
  let host := projectSecond Marks Host
  let first := (projectFirst Mark Mark).comp marks
  let second := (projectSecond Mark Mark).comp marks
  let one := blackBigonStackTapeProgram.comp
    ((first.fanout ((projectFirst Tape Names).comp host)).fanout ((projectSecond Tape Names).comp host))
  let readOne := (optionGetD Stack ([],[],[])).comp one
  let parts := (projectSecond Names (prodBitEncoding Tape Visits)).comp readOne
  let two := blackBigonStackTapeProgram.comp
    ((second.fanout ((projectFirst Tape Visits).comp parts)).fanout
      ((projectFirst Names (prodBitEncoding Tape Visits)).comp readOne))
  let readTwo := (optionGetD Stack ([],[],[])).comp two
  let result := (projectFirst Names (prodBitEncoding Tape Visits)).comp readTwo
  let opened := (projectSecond Names (prodBitEncoding Tape Visits)).comp readTwo
  let visits := ((projectSecond Tape Visits).comp parts).fanout ((projectSecond Tape Visits).comp opened)
  let write := (optionSome Output_projectedCornerPairOpen).comp (result.fanout (((projectFirst Tape Visits).comp opened).fanout visits))
  let both := (ofFiniteDomain (prodBitEncoding boolBitEncoding boolBitEncoding) boolBitEncoding
    (fun p => p.1 && p.2)).comp (((optionIsSome Stack).comp one).fanout ((optionIsSome Stack).comp two))
  exact (selectByBool (optionBitEncoding Output_projectedCornerPairOpen)).comp (both.fanout (write.fanout
    (constant Input_projectedCornerPairOpen (optionBitEncoding Output_projectedCornerPairOpen) none)))

attribute [local irreducible] blackBigonStackTapeProgram

attribute [local irreducible] projectedCornerPairOpenProgram

end SymPlGH.Record
