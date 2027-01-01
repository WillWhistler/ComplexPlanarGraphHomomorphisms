module

public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalOpenStartProgram
public import SymPlGH.Source.Numeric.NumericOrbitTourCorrectness
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Paid forward half of a physical path tour

The alternating successor visits both directions of an open path in
one orbit. Start its tour at an actual open port and stop after the
other open port. A closed component retains its full successor tour.
All operations are paid framed-list programs on the public graph word.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured

abbrev N_binaryLowDegreePhysicalForwardTour := SymPlGH.natBitEncoding
abbrev BinaryLowDegreePhysicalForwardTour.NN := SymPlGH.prodBitEncoding N_binaryLowDegreePhysicalForwardTour N_binaryLowDegreePhysicalForwardTour
open BinaryLowDegreePhysicalForwardTour
abbrev BinaryLowDegreePhysicalForwardTour.Edges := SymPlGH.listBitEncoding NN
abbrev Row_binaryLowDegreePhysicalForwardTour := SymPlGH.listBitEncoding N_binaryLowDegreePhysicalForwardTour
abbrev Input_binaryLowDegreePhysicalForwardTour := SymPlGH.prodBitEncoding Edges N_binaryLowDegreePhysicalForwardTour

/-- Rerun the paid successor orbit from the first open port in the
selected orbit. If no open port exists, retain the selected seed. -/
noncomputable def binaryLowDegreePhysicalOrientedTourProgram :
    Program (List (ℕ × ℕ) × ℕ) (List ℕ) Input_binaryLowDegreePhysicalForwardTour Row_binaryLowDegreePhysicalForwardTour := by
  let edges : Program _ _ Input_binaryLowDegreePhysicalForwardTour Edges := projectFirst Edges N_binaryLowDegreePhysicalForwardTour
  let start := binaryLowDegreePhysicalOpenStartProgram
  exact binaryLowDegreePhysicalOrbitProgram.comp (edges.fanout start)

/-- The oriented tour of a seed is the successor orbit of the seed's open start. -/
@[simp] theorem binaryLowDegreePhysicalOrientedTourProgram_run
    (edges : List (ℕ × ℕ)) (seed : ℕ) :
    binaryLowDegreePhysicalOrientedTourProgram.run (edges, seed) =
      binaryLowDegreePhysicalOrbitProgram.run
        (edges, binaryLowDegreePhysicalOpenStartProgram.run (edges, seed)) := by
  simp [binaryLowDegreePhysicalOrientedTourProgram]

/-- The second listed open port on the reoriented tour, with the
first open port as a total fallback for a closed or malformed row. -/
noncomputable def binaryLowDegreePhysicalOtherOpenProgram :
    Program (List (ℕ × ℕ) × ℕ) ℕ Input_binaryLowDegreePhysicalForwardTour N_binaryLowDegreePhysicalForwardTour := by
  let edges : Program _ _ Input_binaryLowDegreePhysicalForwardTour Edges := projectFirst Edges N_binaryLowDegreePhysicalForwardTour
  let start := binaryLowDegreePhysicalOpenStartProgram
  let openPorts := binaryLowDegreeOpenPortsOnTourProgram.comp
    (edges.fanout start)
  let others := (dropFirstFramedList N_binaryLowDegreePhysicalForwardTour).comp openPorts
  let fallback := (singletonFramedList N_binaryLowDegreePhysicalForwardTour).comp start
  let candidates := (appendFramedList N_binaryLowDegreePhysicalForwardTour).comp (others.fanout fallback)
  let zero := constant Input_binaryLowDegreePhysicalForwardTour N_binaryLowDegreePhysicalForwardTour 0
  exact (selectFramedListGetD N_binaryLowDegreePhysicalForwardTour 0).comp (zero.fanout candidates)

/-- The other open port program returns the open port on the tour beyond the open start. -/
@[simp] theorem binaryLowDegreePhysicalOtherOpenProgram_run
    (edges : List (ℕ × ℕ)) (seed : ℕ) :
    binaryLowDegreePhysicalOtherOpenProgram.run (edges, seed) =
      (((binaryLowDegreeOpenPortsOnTourProgram.run
        (edges, binaryLowDegreePhysicalOpenStartProgram.run
          (edges, seed))).drop 1) ++
        [binaryLowDegreePhysicalOpenStartProgram.run
          (edges, seed)])[0]?.getD 0 := by
  simp [binaryLowDegreePhysicalOtherOpenProgram]

/-- Print the forward path of physical port IDs, inclusive of both
open ends. On a closed component the chosen fallback makes this a
total, source-paid list operation. -/
noncomputable def binaryLowDegreePhysicalForwardTourProgram :
    Program (List (ℕ × ℕ) × ℕ) (List ℕ) Input_binaryLowDegreePhysicalForwardTour Row_binaryLowDegreePhysicalForwardTour := by
  let tour := binaryLowDegreePhysicalOrientedTourProgram
  let other := binaryLowDegreePhysicalOtherOpenProgram
  let rank := (firstIndexFramedList N_binaryLowDegreePhysicalForwardTour).comp (other.fanout tour)
  let prefixCount := add.comp (rank.fanout (constant Input_binaryLowDegreePhysicalForwardTour N_binaryLowDegreePhysicalForwardTour 1))
  let tourLength := (lengthFramedList N_binaryLowDegreePhysicalForwardTour).comp tour
  let edges : Program _ _ Input_binaryLowDegreePhysicalForwardTour Edges := projectFirst Edges N_binaryLowDegreePhysicalForwardTour
  let start := binaryLowDegreePhysicalOpenStartProgram
  let openPorts := binaryLowDegreeOpenPortsOnTourProgram.comp
    (edges.fanout start)
  let otherPorts := (dropFirstFramedList N_binaryLowDegreePhysicalForwardTour).comp openPorts
  let hasOther := lessThan.comp
    ((constant Input_binaryLowDegreePhysicalForwardTour N_binaryLowDegreePhysicalForwardTour 0).fanout
      ((lengthFramedList N_binaryLowDegreePhysicalForwardTour).comp otherPorts))
  let count := (selectByBool N_binaryLowDegreePhysicalForwardTour).comp
    (hasOther.fanout (prefixCount.fanout tourLength))
  exact (takeFramedList N_binaryLowDegreePhysicalForwardTour).comp (count.fanout tour)

/-- The forward tour program orients the tour from the open start towards the other open port. -/
@[simp] theorem binaryLowDegreePhysicalForwardTourProgram_run
    (edges : List (ℕ × ℕ)) (seed : ℕ) :
    binaryLowDegreePhysicalForwardTourProgram.run (edges, seed) =
      let tour := binaryLowDegreePhysicalOrientedTourProgram.run
        (edges, seed)
      let other := binaryLowDegreePhysicalOtherOpenProgram.run
        (edges, seed)
      let openPorts := binaryLowDegreeOpenPortsOnTourProgram.run
        (edges, binaryLowDegreePhysicalOpenStartProgram.run
          (edges, seed))
      tour.take (if 0 < (openPorts.drop 1).length
        then tour.idxOf other + 1 else tour.length) := by
  simp [binaryLowDegreePhysicalForwardTourProgram]

/-- Batch the exact forward path or cycle tour over the already paid
one-per-interaction-component seed roster. -/
noncomputable def binaryLowDegreePhysicalForwardToursProgram :
    Program (List (ℕ × ℕ)) (List (List ℕ)) Edges
      (SymPlGH.listBitEncoding Row_binaryLowDegreePhysicalForwardTour) :=
  (retainedWordRow binaryLowDegreePhysicalForwardTourProgram).comp
    ((Program.identity Edges).fanout
      binaryLowDegreePhysicalComponentSeedsProgram)

/-- The forward tours program computes the forward tour of every component seed. -/
@[simp] theorem binaryLowDegreePhysicalForwardToursProgram_run
    (edges : List (ℕ × ℕ)) :
    binaryLowDegreePhysicalForwardToursProgram.run edges =
      (binaryLowDegreePhysicalComponentSeedsProgram.run edges).map
        (fun seed => binaryLowDegreePhysicalForwardTourProgram.run
          (edges, seed)) := by
  simp [binaryLowDegreePhysicalForwardToursProgram]

end SymPlGH.GHStatement
