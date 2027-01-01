module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedRowProgram
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# Source-paid root-row replication with an input exponent

The fixed-exponent BG thickening printer uses a constant marker row.
Moment interpolation needs one standard-TM2 machine whose input
contains the exponent. This module supplies its first physical
piece: each root label is copied a unary input number of times, in
source-variable-major order.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity.Structured

abbrev GraphMatrixTwoEquivUniformRootRow.N := natBitEncoding
open GraphMatrixTwoEquivUniformRootRow
abbrev GraphMatrixTwoEquivUniformRootRow.U := unaryNatBitEncoding
abbrev GraphMatrixTwoEquivUniformRootRow.L := listBitEncoding N

/-- One root label is printed once per input-paid unary marker. -/
noncomputable def uniformReplicateRootLabelProgram :
    Program (ℕ × ℕ) (List ℕ)
      (prodBitEncoding N U) L := by
  let root := projectFirst N U
  let copies := projectSecond N U
  exact (retainedWordRow
    (projectFirst N unitBitEncoding)).comp
      (root.fanout (unaryMarkers.comp copies))

/-- The program repeats a root label the given number of times. -/
@[simp] theorem uniformReplicateRootLabelProgram_run
    (root copies : ℕ) :
    uniformReplicateRootLabelProgram.run (root, copies) =
      List.replicate copies root := by
  simp [uniformReplicateRootLabelProgram, unaryMarkers]

/-- The retained unary copy count is shared across the complete
framed source-root list. -/
noncomputable def uniformRepeatedRootLabelsProgram :
    Program (List ℕ × ℕ) (List ℕ)
      (prodBitEncoding L U) L := by
  let client := uniformReplicateRootLabelProgram.comp
    (swapProduct U N)
  exact (flattenFramedList N).comp
    ((retainedWordRow client).comp (swapProduct L U))

/-- The program repeats every root label the given number of times. -/
@[simp] theorem uniformRepeatedRootLabelsProgram_run
    (roots : List ℕ) (copies : ℕ) :
    uniformRepeatedRootLabelsProgram.run (roots, copies) =
      (roots.map fun root => List.replicate copies root).flatten := by
  simp [uniformRepeatedRootLabelsProgram,
    uniformReplicateRootLabelProgram]
  have hmarkers : (unaryMarkers.run copies).length = copies := by
    simp [unaryMarkers]
  rw [hmarkers]

/-- Exponent `t` in unary is incremented by one in unary, then
passed to the uniform row writer. -/
noncomputable def positiveExponentRootLabelsProgram :
    Program (List ℕ × ℕ) (List ℕ)
      (prodBitEncoding L U) L := by
  let roots := projectFirst L U
  let exponent := projectSecond L U
  let one := constant (prodBitEncoding L U) U 1
  let copies := addUnary.comp (exponent.fanout one)
  exact uniformRepeatedRootLabelsProgram.comp
    (roots.fanout copies)

/-- The program writes the root labels for a positive exponent. -/
@[simp] theorem positiveExponentRootLabelsProgram_run
    (roots : List ℕ) (t : ℕ) :
    positiveExponentRootLabelsProgram.run (roots, t) =
      (repeatedRootLabelsProgram t).run roots := by
  simp [positiveExponentRootLabelsProgram]

end SymPlGH.Problem.GraphMatrix
