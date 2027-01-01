module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPLagrangeRecoveryMachine
public import SymPlGH.Problem.Nonplanar.NonplanarCSPWeightedSumMachine
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed recovery from a CSP power-query answer transcript

The source code determines candidate nodes and source/purified value
pairs. The answer list is interpolated in candidate order and then fed
to the certified final weighted sum. Every stage is a standard TM2
program on the public exact-value encoding.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- Recover the source CSP partition value from the physical raw code
and ordered purified power-query answers. -/
noncomputable def CSP.RawInstance.exactPurifiedRecoveryTranscriptProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program (CSP.RawInstance × List P.K) P.K
      (prodBitEncoding CSP.RawInstance.complexityBitEncoding
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let V := valueBitEncoding P
  let R := listBitEncoding V
  let C := CSP.RawInstance.complexityBitEncoding
  let input := prodBitEncoding C R
  let code : Program (CSP.RawInstance × List P.K)
      CSP.RawInstance input C := projectFirst C R
  let answers : Program (CSP.RawInstance × List P.K)
      (List P.K) input R := projectSecond C R
  let nodes :=
    (CSP.RawInstance.exactDistinctCandidateValuesProgram P L pure).comp code
  let counts := (bitizedLagrangeRecoveryVectorProgram P).comp
    (nodes.fanout answers)
  let pairs :=
    (CSP.RawInstance.distinctSourceCandidatePairsProgram P L pure).comp code
  exact (postInterpolationWeightedSumProgram P).comp
    ((nodes.fanout counts).fanout pairs)

/-- The purified recovery transcript program computes the recovered value from the candidate nodes
    and the power-query answers. -/
@[simp] theorem CSP.RawInstance.exactPurifiedRecoveryTranscriptProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (code : CSP.RawInstance) (answers : List P.K) :
    (CSP.RawInstance.exactPurifiedRecoveryTranscriptProgram
      P L pure).run (code, answers) =
      let nodes :=
        (CSP.RawInstance.exactDistinctCandidateValuesProgram
          P L pure).run code
      let counts := (bitizedLagrangeRecoveryVectorProgram P).run
        (nodes, answers)
      let pairs :=
        (CSP.RawInstance.distinctSourceCandidatePairsProgram
          P L pure).run code
      (postInterpolationWeightedSumProgram P).run
        ((nodes, counts), pairs) := by
  simp [CSP.RawInstance.exactPurifiedRecoveryTranscriptProgram]

end SymPlGH.Problem
