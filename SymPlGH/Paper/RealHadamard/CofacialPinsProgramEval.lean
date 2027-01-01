module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramGraph
public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramDefs
public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramPhase
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanCosetPrinter

/-!
# The evaluator with cofacial pins

The evaluator reads the graph code and its pins and returns the shore count, the
twin factor, `4` per free vertex and the value of the label system: `0` if the
label system is inconsistent, and otherwise the sign of the phase at the offset of
the coset printed from the elimination, times the first component of the
pair-completion value of the phase table on its generators.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH.Problem.GraphMatrix SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured
open SymPlGH.Bridge SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- The sum over the label system. -/
noncomputable def labelSystemValue (n : ℕ) (edges : List (ℕ × ℕ)) (table : List (Option ℕ)) : ℤ :=
  match boolBasisAddRows (List.replicate (2 * n) none) (labelRows n edges table) with
  | none => 0
  | some basis =>
      let coset := booleanCosetOfBasis basis
      let phaseTable := cofacialPhaseTable n edges (pinFrequencyBits table) coset.1 coset.2
      (if phaseTable.1 then -1 else 1) * (booleanFullPhaseGaussianPair phaseTable.2).1

/-- The evaluator on numeric data: vertex count, edge occurrences and pins. -/
noncomputable def cofacialEvaluateNumeric (n : ℕ) (edges pins : List (ℕ × ℕ)) : ℤ :=
  (shoreSolutionCount n edges pins : ℤ) * twinFactorValue n edges (pinTable n pins) *
    4 ^ freeVertexCount (pinTable n pins) * labelSystemValue n edges (pinTable n pins)

/-- The evaluator on a pinned graph code. -/
noncomputable def cofacialEvaluate (source : PinnedGraphCode 64) : ℤ :=
  cofacialEvaluateNumeric source.val.1.val.variableCount (codeEdges source) source.val.2

end SymPlGH.Paper.RealHadamard
