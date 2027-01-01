module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetPowerTwoNodesProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Graph-source-paid interpolation nodes

The checked graph word carries the declared vertex count in unary and
the ordered edge occurrences as a framed list. The latter frames pay
for a degree-bound node row used by the center interpolation.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev GraphMatrixIndependentSetSourceNodesProgram.U := unaryNatBitEncoding
open GraphMatrixIndependentSetSourceNodesProgram
abbrev GraphMatrixIndependentSetSourceNodesProgram.E := listBitEncoding RawConstraint.bitEncoding
abbrev Q_graphMatrixIndependentSetSourceNodesProgram := ratBitEncoding
abbrev GraphMatrixIndependentSetSourceNodesProgram.QR := listBitEncoding Q_graphMatrixIndependentSetSourceNodesProgram

/-- Read the number of ordered edge occurrences from the framed list
in the checked graph's physical word, returning it in unary. -/
noncomputable def independentSetSourceEdgeCountProgram :
    Program Code ℕ bitEncoding U := by
  let raw : Program (ℕ × List RawConstraint) ℕ (prodBitEncoding U E) U :=
    (framedListLengthUnary RawConstraint.bitEncoding).comp
      (projectSecond U E)
  have hpoly : PolytimeComputable bitEncoding U
      (fun source : Code => source.val.constraints.length) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : Code => source.val.serialise)
      (function := fun source : Code => source.val.constraints.length)
      (raw := raw.polytime)
    · intro source
      rfl
    · intro source
      rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- `independentSetSourceEdgeCountProgram` returns the number of constraints of the source. -/
@[simp] theorem independentSetSourceEdgeCountProgram_run
    (source : Code) :
    independentSetSourceEdgeCountProgram.run source =
      source.val.constraints.length := rfl

/-- Print `1,2,...,2^m` from the `m` physical edge frames of a
checked graph source. -/
noncomputable def independentSetCenterNodeRowProgram :
    Program Code (List ℚ) bitEncoding QR :=
  independentSetPowerTwoNodeRowProgram.comp
    independentSetSourceEdgeCountProgram

/-- The node row program writes the interpolation nodes. -/
@[simp] theorem independentSetCenterNodeRowProgram_run
    (source : Code) :
    independentSetCenterNodeRowProgram.run source =
      (List.range (source.val.constraints.length + 1)).map
        fun index => (2 : ℚ) ^ index := by
  simp [independentSetCenterNodeRowProgram]

end SymPlGH.Problem.GraphMatrix
