module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGCloneNaturalNormalizationProgram
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-paid power-of-two interpolation nodes

The independent-set reductions sample polynomials at `2^k` for a
source-declared range of indices. A unary cap pays for both the row
length and the conversion of each binary index to a unary exponent.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixIndependentSetPowerTwoNodesProgram.N := natBitEncoding
open GraphMatrixIndependentSetPowerTwoNodesProgram
abbrev GraphMatrixIndependentSetPowerTwoNodesProgram.U := unaryNatBitEncoding
abbrev Q_graphMatrixIndependentSetPowerTwoNodesProgram := ratBitEncoding
abbrev GraphMatrixIndependentSetPowerTwoNodesProgram.QR := listBitEncoding Q_graphMatrixIndependentSetPowerTwoNodesProgram

/-- A power-of-two node with its exponent capped by a supplied unary
bound. The cap makes this a total polynomial-time physical program. -/
noncomputable def independentSetCappedPowerTwoProgram :
    Program (ℕ × ℕ) ℚ (prodBitEncoding U N) Q_graphMatrixIndependentSetPowerTwoNodesProgram := by
  let exponent := boundedBinaryToUnary.comp (swapProduct U N)
  let base := constant (prodBitEncoding U N) Q_graphMatrixIndependentSetPowerTwoNodesProgram 2
  exact bgCloneRationalPowerUnaryProgram.comp
    (base.fanout exponent)

/-- The capped program returns `2 ^ min index bound`. -/
@[simp] theorem independentSetCappedPowerTwoProgram_run
    (bound index : ℕ) :
    independentSetCappedPowerTwoProgram.run (bound, index) =
      (2 : ℚ) ^ min index bound := by
  simp [independentSetCappedPowerTwoProgram]

/-- Print the ordered rational nodes `1,2,...,2^n` from a unary
degree bound `n`. -/
noncomputable def independentSetPowerTwoNodeRowProgram :
    Program ℕ (List ℚ) U QR := by
  let count := successorUnary
  let indices := unaryRange.comp count
  exact (retainedWordRow independentSetCappedPowerTwoProgram).comp
    (count.fanout indices)

/-- The node row lists `2 ^ index` for `index ≤ n`. -/
@[simp] theorem independentSetPowerTwoNodeRowProgram_run
    (n : ℕ) :
    independentSetPowerTwoNodeRowProgram.run n =
      (List.range (n + 1)).map fun index => (2 : ℚ) ^ index := by
  rw [independentSetPowerTwoNodeRowProgram]
  simp only [Program.comp_run, Program.fanout_run,
    retainedWordRow_run, successorUnary_run, unaryRange_run,
    independentSetCappedPowerTwoProgram_run]
  apply List.map_congr_left
  intro index hindex
  have hlt : index < n + 1 := List.mem_range.mp hindex
  simp [Nat.le_of_lt hlt]

end SymPlGH.Problem.GraphMatrix
