module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivRootClasses
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRootListProgram

/-!
# Source-paid rows for both equality families

Each equality graph word already has a standard-TM2 component-root
label program and a fixed-root extractor. Running both on the two
physical input words gives the four rows required by the concrete
root-indexed weighted-CSP graph writer.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixTwoEquivRootRowsProgram.N := natBitEncoding
open GraphMatrixTwoEquivRootRowsProgram
abbrev GraphMatrixTwoEquivRootRowsProgram.L := listBitEncoding N
abbrev GraphMatrixTwoEquivRootRowsProgram.Pair := prodBitEncoding L L
abbrev GraphMatrixTwoEquivRootRowsProgram.Packet := prodBitEncoding Pair Pair

/-- First and second fixed-root rows, then first and second full
component-label rows. The source pays for both input graph words. -/
noncomputable def twoEquivRootRowsProgram :
    Program (Code × Code)
      ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (prodBitEncoding bitEncoding bitEncoding) Packet := by
  let first : Program (Code × Code) Code
      (prodBitEncoding bitEncoding bitEncoding) bitEncoding :=
    projectFirst bitEncoding bitEncoding
  let second : Program (Code × Code) Code
      (prodBitEncoding bitEncoding bitEncoding) bitEncoding :=
    projectSecond bitEncoding bitEncoding
  let firstRoots := checkedFixedRootIndicesProgram.comp first
  let secondRoots := checkedFixedRootIndicesProgram.comp second
  let firstLabels := repeatedComponentLabelsProgram.comp first
  let secondLabels := repeatedComponentLabelsProgram.comp second
  exact (firstRoots.fanout secondRoots).fanout
    (firstLabels.fanout secondLabels)

end SymPlGH.Problem.GraphMatrix
