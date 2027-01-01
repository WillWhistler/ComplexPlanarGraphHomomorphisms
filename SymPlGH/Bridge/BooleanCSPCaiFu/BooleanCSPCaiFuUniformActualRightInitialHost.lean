module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryInitialHost

/-!
# One arbitrary-arity right extension of the unrestricted parity source

The source has one fixed appended right signature, while its old left
parity rows may have any degree. A proof-only maximum of the physical
edge count and a fixed gadget bound supports both sides. The standard
TM2 prints the initial closed host from the raw source word, with no
bound in the program type.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuUniformActualRightInitialHost.Code := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPCaiFuUniformActualRightInitialHost
noncomputable abbrev BooleanCSPCaiFuUniformActualRightInitialHost.CodeBits := closedLabelledRawBackedBitEncoding

/-- One finite parity bound covers the raw source and the fixed actual
boundary, regardless of the appended signature's arity. -/
def caiFuEQcRightSharedBound
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (small : ℕ)
    (input : CaiFuEQcRawSource (P.palette.right ++ [sig])) : ℕ :=
  max input.val.edgeCount small

/-- The number of edges of the input is at most the shared bound. -/
theorem caiFuEQcRightSharedBound_source_le
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (small : ℕ)
    (input : CaiFuEQcRawSource (P.palette.right ++ [sig])) :
    input.val.edgeCount ≤ caiFuEQcRightSharedBound P sig small input :=
  le_max_left _ _

/-- Literal arity-labelled source at the shared bound. All physical
right labels and ordered ports remain unchanged. -/
noncomputable def caiFuEQcRightInitialPlaneInput
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (small : ℕ)
    (input : CaiFuEQcRawSource (P.palette.right ++ [sig])) :
    PlaneInput ((caiFuBoundedEQcPresentation P
      (caiFuEQcRightSharedBound P sig small input)).extend [] [sig]) := by
  let large := caiFuEQcRightSharedBound P sig small input
  let named := P.extend [] [sig]
  let bounded : CaiFuFixedBoundedEQcRawSource named.palette.right large :=
    ⟨input, caiFuEQcRightSharedBound_source_le P sig small input⟩
  exact (caiFuBoundedRightExtensionPlaneCastProgram P large sig).run
    (bounded.toPlaneInput named large)

/-- The initial plane input is the left-arity relabelling of the input. -/
@[simp] theorem caiFuEQcRightInitialPlaneInput_val
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (small : ℕ)
    (input : CaiFuEQcRawSource (P.palette.right ++ [sig])) :
    (caiFuEQcRightInitialPlaneInput P sig small input).val =
      caiFuLeftArityRelabel input.val := by
  unfold caiFuEQcRightInitialPlaneInput
  rw [caiFuBoundedRightExtensionPlaneCastProgram_run_val]
  rfl

/-- The initial closed host interpreted at the proof-only shared
parity bound. Its actual raw-backed word is bound-independent. -/
noncomputable def caiFuEQcRightInitialHostCode
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (small : ℕ)
    (input : CaiFuEQcRawSource (P.palette.right ++ [sig])) : Code :=
  (canonicalExtendedHost
    (caiFuBoundedEQcPresentation P
      (caiFuEQcRightSharedBound P sig small input)) [] [sig]
    (caiFuEQcRightInitialPlaneInput P sig small input)).code

/-- The arity relabeler and generic closed-host writer print the
initial arbitrary-arity right extension at standard-TM2 cost. -/
noncomputable def caiFuEQcRightInitialHostProgram
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (small : ℕ) :
    Program
      (CaiFuEQcRawSource (P.palette.right ++ [sig])) Code
      (caiFuEQcRawSourceBitEncoding (P.palette.right ++ [sig]))
      CodeBits := by
  let right := P.palette.right ++ [sig]
  let Input := caiFuEQcRawSourceBitEncoding right
  let raw : Program (CaiFuEQcRawSource right) RawCode Input
      rawCodeBitEncoding :=
    caiFuLeftArityRelabelProgram.comp
      (Program.eraseSubtype rawCodeBitEncoding
        (CaiFuEQcRawCodeValid right))
  let word := ClosedRawProgram.wordProgram.comp raw
  let output := caiFuEQcRightInitialHostCode P sig small
  have houtput : ∀ input,
      bitstringEncoding.encode (word.run input) =
        CodeBits.encode (output input) := by
    intro input
    let large := caiFuEQcRightSharedBound P sig small input
    let Q := caiFuBoundedEQcPresentation P large
    let source := caiFuEQcRightInitialPlaneInput P sig small input
    change ClosedRawProgram.candidateWord
        (caiFuLeftArityRelabel input.val) =
      CodeBits.encode (canonicalExtendedHost Q [] [sig] source).code
    rw [ClosedRawProgram.candidateWord_eq_closedRawBackedLabelledWord
      (caiFuLeftArityRelabel input.val)
      source.property.1.2.2.1 source.property.1.2.2.2]
    rw [← caiFuEQcRightInitialPlaneInput_val P sig small input]
    exact closedRawBackedLabelledWord_planeInput
      (Q.extend [] [sig]) source
  exact {
    run := output
    outputSize := PolynomialOutputSize.transport_encoding
      id output (by intro input; rfl) houtput word.outputSize
    polytime := PolytimeComputable.transport_encoding
      id output (by intro input; rfl) houtput word.polytime }

/-- The initial host program computes the initial host code. -/
@[simp] theorem caiFuEQcRightInitialHostProgram_run
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (small : ℕ)
    (input : CaiFuEQcRawSource (P.palette.right ++ [sig])) :
    (caiFuEQcRightInitialHostProgram P sig small).run input =
      caiFuEQcRightInitialHostCode P sig small input := rfl

end SymPlGH.Bridge
