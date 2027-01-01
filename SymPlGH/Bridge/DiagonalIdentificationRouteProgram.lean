module

public import SymPlGH.Bridge.DiagonalIdentificationCollisionProgram
public import SymPlGH.Problem.PresentationPfaffianSwapMachine
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Costed two-swap route and shortened occurrence row

Given a physical label row and two selected positions, this program
prints the inverse route table and the row after identifying the two
positions. For malformed positions the program remains total. The
typed surjection bridge is proved separately from the numeric writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev DiagonalIdentificationRouteProgram.N := natBitEncoding
open DiagonalIdentificationRouteProgram
abbrev DiagonalIdentificationRouteProgram.L := listBitEncoding N
abbrev DiagonalIdentificationRouteProgram.NN := prodBitEncoding N N
abbrev DiagonalIdentificationRouteProgram.Input := prodBitEncoding L NN
abbrev DiagonalIdentificationRouteProgram.Output := prodBitEncoding L L

/-- The completely numeric route packet. The first output is the
forward table of the inverse route; the second is the shorter current
label row. -/
def numericIdentificationRouteStep
    (row : List ℕ) (first second : ℕ) :
    List ℕ × List ℕ :=
  let penultimate := row.length - 2
  let final := row.length - 1
  let identity := List.range row.length
  let firstSwap :=
    SymPlGH.Problem.numericSwapList 0 identity
      penultimate first
  let secondPreimage := firstSwap[second]?.getD 0
  let route :=
    SymPlGH.Problem.numericSwapList 0
      (SymPlGH.Problem.numericSwapList 0 identity
        final secondPreimage) penultimate first
  let moved :=
    SymPlGH.Problem.numericSwapList 0
      (SymPlGH.Problem.numericSwapList 0 row
        penultimate first) final secondPreimage
  (route, moved.eraseIdx final)

/-- Standard-TM2 route printer. Every output position is obtained by
a framed-list swap or an indexed deletion; binary input numbers alone
never control an unbounded output loop. -/
noncomputable def numericIdentificationRouteStepProgram :
    Program (List ℕ × (ℕ × ℕ)) (List ℕ × List ℕ)
      Input Output := by
  let row : Program _ (List ℕ) Input L :=
    projectFirst L NN
  let pair : Program _ (ℕ × ℕ) Input NN :=
    projectSecond L NN
  let first : Program _ ℕ Input N :=
    (projectFirst N N).comp pair
  let second : Program _ ℕ Input N :=
    (projectSecond N N).comp pair
  let length : Program _ ℕ Input N :=
    (lengthFramedList N).comp row
  let penultimate : Program _ ℕ Input N :=
    subtract.comp
      (length.fanout (constant Input N 2))
  let final : Program _ ℕ Input N :=
    subtract.comp
      (length.fanout (constant Input N 1))
  let identity : Program _ (List ℕ) Input L :=
    ((mapFramedList (projectFirst N N)).comp
      (enumerateFramedList N)).comp row
  let swap := SymPlGH.Problem.numericSwapFramedListProgram N 0
  let firstTable : Program _ (List ℕ) Input L :=
    swap.comp (identity.fanout (penultimate.fanout first))
  let secondPreimage : Program _ ℕ Input N :=
    (selectFramedListGetD N 0).comp
      (second.fanout firstTable)
  let routeHalf : Program _ (List ℕ) Input L :=
    swap.comp (identity.fanout (final.fanout secondPreimage))
  let route : Program _ (List ℕ) Input L :=
    swap.comp (routeHalf.fanout (penultimate.fanout first))
  let movedFirst : Program _ (List ℕ) Input L :=
    swap.comp (row.fanout (penultimate.fanout first))
  let moved : Program _ (List ℕ) Input L :=
    swap.comp (movedFirst.fanout (final.fanout secondPreimage))
  let reduced : Program _ (List ℕ) Input L :=
    (projectSecond (optionBitEncoding N) L).comp
      ((selectEraseFramedList N).comp (final.fanout moved))
  exact route.fanout reduced

private theorem numeric_identity_row (values : List ℕ) :
    (values.mapIdx fun index entry => (index, entry)).map Prod.fst =
      List.range values.length := by
  rw [List.mapIdx_eq_ofFn]
  simp only [List.ofFn_eq_map, List.map_map,
    Function.comp_def]
  exact List.map_coe_finRange_eq_range

/-- The identification route step program computes one route step. -/
@[simp] theorem numericIdentificationRouteStepProgram_run
    (row : List ℕ) (first second : ℕ) :
    numericIdentificationRouteStepProgram.run
        (row, (first, second)) =
      numericIdentificationRouteStep row first second := by
  have hproj : (projectFirst N N).run =
      (Prod.fst : ℕ × ℕ → ℕ) := by
    funext entry
    rfl
  simp [numericIdentificationRouteStepProgram,
    numericIdentificationRouteStep, hproj, numeric_identity_row]

end SymPlGH.Bridge
