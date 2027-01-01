module

public import SymPlGH.Problem.AlignedMapMeasuredCuts
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveContinuation
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# Select the forward name from the original directed flag

The physical direction bit belongs to the original flag. Its mate
has the opposite bit, so each wire has one canonical forward name.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured
open PlanarHom MultiGraph Kasteleyn

abbrev N_originalCarrierDirections := natBitEncoding
abbrev B_originalCarrierDirections := boolBitEncoding
abbrev OriginalCarrierDirections.Names := listBitEncoding N_originalCarrierDirections
open OriginalCarrierDirections
abbrev Bits_originalCarrierDirections := listBitEncoding B_originalCarrierDirections
abbrev OriginalCarrierDirections.Mark := prodBitEncoding N_originalCarrierDirections B_originalCarrierDirections
abbrev OriginalCarrierDirections.Read := prodBitEncoding Names Mark

def canonicalForwardFlagProgram : Program (List ℕ × (ℕ × Bool)) ℕ Read N_originalCarrierDirections := by
  let item := projectSecond Names Mark
  let here := (projectFirst N_originalCarrierDirections B_originalCarrierDirections).comp item
  let physicalDirection := (projectSecond N_originalCarrierDirections B_originalCarrierDirections).comp item
  let pair := (selectFramedListGetD N_originalCarrierDirections 0).comp (here.fanout (projectFirst Names Mark))
  exact (selectByBool N_originalCarrierDirections).comp (physicalDirection.fanout (here.fanout pair))

/-- Convert the original directed orientation row into the forward
wire address, reading the original mate at a backwards occurrence. -/
def originalCarrierForwardFlagsProgram : Program (List ℕ × List Bool) (List ℕ) (prodBitEncoding Names Bits_originalCarrierDirections) Names :=
  indexedRetainedWordRow canonicalForwardFlagProgram

end SymPlGH.Record
