module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRawCodeProgram
public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateGrid

/-!
# Costed list of raw compact component graph words

One retained copy of the checked source's raw fields and canonical
label row is scanned across every physically printed fixed root.
Each root client writes a compact raw graph word. Validation and the
positive checked-code lift are separate correctness theorems.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixComponentRawListProgram := natBitEncoding
abbrev L_graphMatrixComponentRawListProgram := listBitEncoding N_graphMatrixComponentRawListProgram
abbrev GraphMatrixComponentRawListProgram.R := RawInstance.complexityBitEncoding
open GraphMatrixComponentRawListProgram
abbrev GraphMatrixComponentRawListProgram.T := prodBitEncoding R L_graphMatrixComponentRawListProgram
abbrev GraphMatrixComponentRawListProgram.I := prodBitEncoding T N_graphMatrixComponentRawListProgram

/-- The total raw component word at one nominated numeric root. -/
def rawCompactCodeForRoot (code : RawInstance)
    (labels : List ℕ) (root : ℕ) : RawInstance :=
  rawCompactCode (fiberOriginIndices root labels) code.constraints

/-- The polynomial-time program sending `((code, labels), root)` to `rawCompactCodeForRoot code
    labels root`. -/
noncomputable def rawCompactCodeForRootProgram :
    Program ((RawInstance × List ℕ) × ℕ) RawInstance I R := by
  let retained : Program ((RawInstance × List ℕ) × ℕ)
      (RawInstance × List ℕ) I T := projectFirst T N_graphMatrixComponentRawListProgram
  let root : Program ((RawInstance × List ℕ) × ℕ) ℕ I N_graphMatrixComponentRawListProgram :=
    projectSecond T N_graphMatrixComponentRawListProgram
  let code : Program ((RawInstance × List ℕ) × ℕ)
      RawInstance I R :=
    (projectFirst R L_graphMatrixComponentRawListProgram).comp retained
  let labels : Program ((RawInstance × List ℕ) × ℕ)
      (List ℕ) I L_graphMatrixComponentRawListProgram :=
    (projectSecond R L_graphMatrixComponentRawListProgram).comp retained
  let constraints := RawInstance.constraintListProgram.comp code
  let origins := fiberOriginIndicesProgram.comp (root.fanout labels)
  exact rawCompactCodeProgram.comp (origins.fanout constraints)

/-- `rawCompactCodeForRootProgram` computes `rawCompactCodeForRoot`. -/
@[simp] theorem rawCompactCodeForRootProgram_run
    (code : RawInstance) (labels : List ℕ) (root : ℕ) :
    rawCompactCodeForRootProgram.run ((code, labels), root) =
      rawCompactCodeForRoot code labels root := by
  simp [rawCompactCodeForRootProgram, rawCompactCodeForRoot]

/-- Proof erasure exposes a checked graph's raw physical word under
the same byte encoding. -/
noncomputable def checkedRawGraphProgram :
    Program Code RawInstance bitEncoding R := by
  have hpoly : PolytimeComputable bitEncoding R
      (fun code : Code => code.val) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun code : Code => code.val)
      (function := fun code : Code => code.val)
      (raw := (Program.identity R).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime bitEncoding R
    (fun code : Code => code.val) hpoly

/-- `checkedRawGraphProgram` returns the underlying raw graph. -/
@[simp] theorem checkedRawGraphProgram_run (code : Code) :
    checkedRawGraphProgram.run code = code.val := rfl

/-- Total semantic list emitted by the raw writer. -/
def rawCompactComponentList (code : Code) : List RawInstance :=
  (fixedRootIndices (rawRepeatedComponentLabels code.val)).map
    (rawCompactCodeForRoot code.val
      (rawRepeatedComponentLabels code.val))

/-- Source-paid standard TM2 writer for the finite raw-code list.
The repeated root-row computation is polynomial and physically
derived from the complete public input word. -/
noncomputable def rawCompactComponentListProgram :
    Program Code (List RawInstance) bitEncoding
      (listBitEncoding R) := by
  let retained := checkedRawGraphProgram.fanout
    repeatedComponentLabelsProgram
  let roots := checkedFixedRootIndicesProgram
  exact (retainedWordRow rawCompactCodeForRootProgram).comp
    (retained.fanout roots)

/-- The raw component list program lists the components. -/
@[simp] theorem rawCompactComponentListProgram_run
    (code : Code) :
    rawCompactComponentListProgram.run code =
      rawCompactComponentList code := by
  simp [rawCompactComponentListProgram, rawCompactComponentList]

end SymPlGH.Problem.GraphMatrix
