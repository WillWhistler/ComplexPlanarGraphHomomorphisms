module

public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalPortRoster
public import SymPlGH.Source.TwoMatchingClosedOrbit
public import SymPlGH.Algorithm.Pfaffian.NumericOrbitScanBridge
public import SymPlGH.Source.Numeric.NumericOrbitTourToList

/-!
# Paid public orbit tour from an open physical port

The public graph edge list prints the complete successor table, then
the finite-orbit TM2 prints its first-occurrence tour. At an
open end the edge mate moves the starting port, so the output is the
exact mathematical permutation cycle, with no connectivity oracle.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured
open scoped Classical

abbrev N_binaryLowDegreePhysicalOrbitProgram := SymPlGH.natBitEncoding
abbrev NN_binaryLowDegreePhysicalOrbitProgram := SymPlGH.prodBitEncoding N_binaryLowDegreePhysicalOrbitProgram N_binaryLowDegreePhysicalOrbitProgram
abbrev BinaryLowDegreePhysicalOrbitProgram.Edges := SymPlGH.listBitEncoding NN_binaryLowDegreePhysicalOrbitProgram
open BinaryLowDegreePhysicalOrbitProgram
abbrev Row_binaryLowDegreePhysicalOrbitProgram := SymPlGH.listBitEncoding N_binaryLowDegreePhysicalOrbitProgram

/-- The source-paid complete table followed by the paid
permutation-tour scanner. The start is a numeric half-edge ID. -/
noncomputable def binaryLowDegreePhysicalOrbitProgram :
    Program (List (ℕ × ℕ) × ℕ) (List ℕ)
      (SymPlGH.prodBitEncoding Edges N_binaryLowDegreePhysicalOrbitProgram) Row_binaryLowDegreePhysicalOrbitProgram := by
  let edges : Program _ _ _ Edges := projectFirst Edges N_binaryLowDegreePhysicalOrbitProgram
  let start : Program _ _ _ N_binaryLowDegreePhysicalOrbitProgram := projectSecond Edges N_binaryLowDegreePhysicalOrbitProgram
  let table := binaryLowDegreeNumericSuccessorTableProgram.comp edges
  exact numericOrbitTourProgram.comp (table.fanout start)

/-- The orbit program computes the orbit of a start. -/
@[simp] theorem binaryLowDegreePhysicalOrbitProgram_run
    (edges : List (ℕ × ℕ)) (start : ℕ) :
    binaryLowDegreePhysicalOrbitProgram.run (edges, start) =
      numericOrbitTour
        (binaryLowDegreeNumericSuccessorTableProgram.run edges) start := by
  simp [binaryLowDegreePhysicalOrbitProgram]

end SymPlGH.GHStatement
