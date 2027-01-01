module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationReverseQueries
public import SymPlGH.Problem.Nonplanar.NonplanarCSPRecoveryTranscript

/-!
# Costed recovery for reverse CSP purification

The reverse transcript interpolates class counts at original product
nodes. It then weights each count by the corresponding purified
product. The pair table and Lagrange machines are the same fixed-field
programs used by forward purification, with the pair order swapped.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators Matrix
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- Exact-field standard-TM2 recovery from original-language power
query answers to the purified CSP value. -/
noncomputable def CSP.RawInstance.reversePurificationRecoveryTranscriptProgram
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
    (CSP.RawInstance.exactDistinctCandidateValuesProgram
      P L id).comp code
  let counts := (bitizedLagrangeRecoveryVectorProgram P).comp
    (nodes.fanout answers)
  let pairs :=
    (CSP.RawInstance.distinctSourceCandidatePairsProgram
      P L pure).comp code
  let reversePairs :=
    (mapFramedList (swapProduct V V)).comp pairs
  exact (postInterpolationWeightedSumProgram P).comp
    ((nodes.fanout counts).fanout reversePairs)

/-- The reverse purification recovery transcript program computes the recovered value from the
    candidate nodes and the answers. -/
@[simp] theorem CSP.RawInstance.reversePurificationRecoveryTranscriptProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (code : CSP.RawInstance)
    (answers : List P.K) :
    (CSP.RawInstance.reversePurificationRecoveryTranscriptProgram
      P L pure).run (code, answers) =
      let nodes :=
        (CSP.RawInstance.exactDistinctCandidateValuesProgram
          P L id).run code
      let counts :=
        (bitizedLagrangeRecoveryVectorProgram P).run
          (nodes, answers)
      let pairs :=
        (CSP.RawInstance.distinctSourceCandidatePairsProgram
          P L pure).run code
      (postInterpolationWeightedSumProgram P).run
        ((nodes, counts), pairs.map Prod.swap) := by
  simp only [CSP.RawInstance.reversePurificationRecoveryTranscriptProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    mapFramedList_run]
  congr 1

end SymPlGH.Problem
