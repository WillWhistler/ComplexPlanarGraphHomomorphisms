module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPOnlyLabelImagesProgram

/-!
# Fixed-table homomorphic change recovery transcript

The raw source code and its oracle answer row determine the candidate
nodes, their homomorphic images, the positive-moment class weights, and
the final changed value. Each operation is a standard polynomial-time
TM2 program over one fixed presented field.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- Complete costed recovery from one selected-table positive-moment
answer row. The value change is used only at the fixed finite factor
table, through the candidate-pair printer. -/
noncomputable def CSP.RawInstance.onlyLabelChangeRecoveryTranscriptProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (change : P.K → P.K) :
    Program (CSP.RawInstance × List P.K) P.K
      (prodBitEncoding
        CSP.RawInstance.complexityBitEncoding
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let V := valueBitEncoding P
  let R := listBitEncoding V
  let source :=
    projectFirst CSP.RawInstance.complexityBitEncoding R
  let answers :=
    projectSecond CSP.RawInstance.complexityBitEncoding R
  let nodes :=
    (CSP.RawInstance.onlyLabelProductCandidatesProgram
      P L chosen).comp source
  let images :=
    (CSP.RawInstance.onlyLabelChangeImagesProgram
      P L chosen change).comp source
  exact (selectedChangeRecoveryProgram P).comp
    ((nodes.fanout answers).fanout images)

/-- The single-label recovery transcript program runs the selected change recovery program on the
    product candidates of the code, the answers and the changed images of the code. -/
@[simp] theorem CSP.RawInstance.onlyLabelChangeRecoveryTranscriptProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (change : P.K → P.K)
    (code : CSP.RawInstance)
    (answers : List P.K) :
    (CSP.RawInstance.onlyLabelChangeRecoveryTranscriptProgram
      P L chosen change).run (code, answers) =
      (selectedChangeRecoveryProgram P).run
        (((CSP.RawInstance.onlyLabelProductCandidatesProgram
          P L chosen).run code, answers),
          (CSP.RawInstance.onlyLabelChangeImagesProgram
            P L chosen change).run code) := by
  simp [CSP.RawInstance.onlyLabelChangeRecoveryTranscriptProgram]

end SymPlGH.Problem
