module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetPowerTwoNodesProgram

/-!
# Source-paid nodes for a fixed rational base

A unary dimension prints the ordered nodes `base^0, ..., base^n`.
Each binary position is capped by the physical unary row length before
it becomes an exponent. The base is fixed when the program is built.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixFixedRationalPowerNodes.N := natBitEncoding
open GraphMatrixFixedRationalPowerNodes
abbrev GraphMatrixFixedRationalPowerNodes.U := unaryNatBitEncoding
abbrev Q_graphMatrixFixedRationalPowerNodes := ratBitEncoding
abbrev GraphMatrixFixedRationalPowerNodes.QR := listBitEncoding Q_graphMatrixFixedRationalPowerNodes

/-- One rational power with a unary physical cap on its exponent. -/
noncomputable def fixedRationalCappedPowerProgram (base : ℚ) :
    Program (ℕ × ℕ) ℚ (prodBitEncoding U N) Q_graphMatrixFixedRationalPowerNodes := by
  let exponent := boundedBinaryToUnary.comp (swapProduct U N)
  let fixedBase := constant (prodBitEncoding U N) Q_graphMatrixFixedRationalPowerNodes base
  exact bgCloneRationalPowerUnaryProgram.comp
    (fixedBase.fanout exponent)

/-- The capped power program returns `base ^ min index bound`. -/
@[simp] theorem fixedRationalCappedPowerProgram_run
    (base : ℚ) (bound index : ℕ) :
    (fixedRationalCappedPowerProgram base).run (bound, index) =
      base ^ min index bound := by
  simp [fixedRationalCappedPowerProgram]

/-- Print `n+1` powers from a unary dimension. -/
noncomputable def fixedRationalPowerNodeRowProgram (base : ℚ) :
    Program ℕ (List ℚ) U QR := by
  let count := successorUnary
  let indices := unaryRange.comp count
  exact (retainedWordRow
    (fixedRationalCappedPowerProgram base)).comp
      (count.fanout indices)

/-- The power node row lists `base ^ index` for `index ≤ n`. -/
@[simp] theorem fixedRationalPowerNodeRowProgram_run
    (base : ℚ) (n : ℕ) :
    (fixedRationalPowerNodeRowProgram base).run n =
      (List.range (n + 1)).map fun index => base ^ index := by
  rw [fixedRationalPowerNodeRowProgram]
  simp only [Program.comp_run, Program.fanout_run,
    retainedWordRow_run, successorUnary_run, unaryRange_run,
    fixedRationalCappedPowerProgram_run]
  apply List.map_congr_left
  intro index hindex
  have hlt : index < n + 1 := List.mem_range.mp hindex
  simp [Nat.le_of_lt hlt]

/-- Distinct positive powers provide valid interpolation nodes when
the fixed base differs from one. -/
theorem fixedRationalPowerNodeRow_nodup
    (base : ℚ) (n : ℕ) (hpos : 0 < base) (hne : base ≠ 1) :
    ((fixedRationalPowerNodeRowProgram base).run n).Nodup := by
  rw [fixedRationalPowerNodeRowProgram_run]
  exact List.Nodup.map (pow_right_injective₀ hpos hne)
    (List.nodup_range (n := n + 1))

end SymPlGH.Problem.GraphMatrix
