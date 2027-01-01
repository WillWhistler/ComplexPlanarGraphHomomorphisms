module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryForeignScan
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedActualDoubleOneTransfer
public import SymPlGH.Bridge.Challenge.ChallengeClosedRawProgram
public import SymPlGH.Bridge.Gadget.GadgetCanonicalHostMachine

/-!
# Uniform raw source to the first physical binary host

The input is the unrestricted raw parity source with one named right
binary row. Its existing physical left rows keep their arbitrary
degrees. Only a proof chooses a finite EQc bound covering the source
and fixed actual gadget; the standard TM2 prints the complete closed
host directly from the raw input word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuOrderedBinaryInitialHost.Code := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPCaiFuOrderedBinaryInitialHost
noncomputable abbrev BooleanCSPCaiFuOrderedBinaryInitialHost.CodeBits := closedLabelledRawBackedBitEncoding

/-- One witness bound covers every physical source edge and every
internal parity row of the fixed actual binary gadget. -/
def caiFuEQcBinarySharedBound
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) : ℕ :=
  max input.val.edgeCount small

/-- The number of edges of the input is at most the shared bound. -/
theorem caiFuEQcBinarySharedBound_source_le
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    input.val.edgeCount ≤
      caiFuEQcBinarySharedBound P table small input :=
  le_max_left _ _

/-- The shared bound of the initial binary host dominates the given gadget bound. -/
theorem caiFuEQcBinarySharedBound_gadget_le
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    small ≤ caiFuEQcBinarySharedBound P table small input :=
  le_max_right _ _

/-- The exact arity-relabeled source code at the shared bound, cast
between the two literally equal right-extended parity palettes. -/
noncomputable def caiFuEQcBinaryInitialPlaneInput
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    PlaneInput
      ((caiFuBoundedEQcPresentation P
        (caiFuEQcBinarySharedBound P table small input)).extend []
        [caiFuBinaryCoreSignature table]) := by
  let sig := caiFuBinaryCoreSignature table
  let large := caiFuEQcBinarySharedBound P table small input
  let named := P.extend [] [sig]
  let bounded : CaiFuFixedBoundedEQcRawSource named.palette.right large :=
    ⟨input, caiFuEQcBinarySharedBound_source_le P table small input⟩
  let source := bounded.toPlaneInput named large
  exact (caiFuBoundedRightExtensionPlaneCastProgram
    P large sig).run source

/-- The initial plane input is the left-arity relabelling of the input. -/
@[simp] theorem caiFuEQcBinaryInitialPlaneInput_val
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    (caiFuEQcBinaryInitialPlaneInput P table small input).val =
      caiFuLeftArityRelabel input.val := by
  unfold caiFuEQcBinaryInitialPlaneInput
  rw [caiFuBoundedRightExtensionPlaneCastProgram_run_val]
  rfl

/-- The semantic initial host at an input-paid proof bound. The output
word itself is the same closed labelled graph for every bound. -/
noncomputable def caiFuEQcBinaryInitialHostCode
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) : Code :=
  (canonicalExtendedHost
    (caiFuBoundedEQcPresentation P
      (caiFuEQcBinarySharedBound P table small input)) []
    [caiFuBinaryCoreSignature table]
    (caiFuEQcBinaryInitialPlaneInput P table small input)).code

/-- The first physical code's bytes are obtained by arity relabeling
and the generic closed raw-code constructor. The chosen palette bound
is used only in the correctness proof, not in the program type. -/
noncomputable def caiFuEQcBinaryInitialHostProgram
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      Code
      (caiFuEQcRawSourceBitEncoding
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      CodeBits := by
  let right := P.palette.right ++ [caiFuBinaryCoreSignature table]
  let Input := caiFuEQcRawSourceBitEncoding right
  let raw : Program (CaiFuEQcRawSource right) RawCode Input
      rawCodeBitEncoding :=
    caiFuLeftArityRelabelProgram.comp
      (Program.eraseSubtype rawCodeBitEncoding
        (CaiFuEQcRawCodeValid right))
  let word := ClosedRawProgram.wordProgram.comp raw
  let output := caiFuEQcBinaryInitialHostCode P table small
  have houtput : ∀ input,
      bitstringEncoding.encode (word.run input) =
        CodeBits.encode (output input) := by
    intro input
    let large := caiFuEQcBinarySharedBound P table small input
    let Q := caiFuBoundedEQcPresentation P large
    let source := caiFuEQcBinaryInitialPlaneInput P table small input
    change ClosedRawProgram.candidateWord
        (caiFuLeftArityRelabel input.val) =
      CodeBits.encode (canonicalExtendedHost Q []
        [caiFuBinaryCoreSignature table] source).code
    rw [ClosedRawProgram.candidateWord_eq_closedRawBackedLabelledWord
      (caiFuLeftArityRelabel input.val)
      source.property.1.2.2.1 source.property.1.2.2.2]
    rw [← caiFuEQcBinaryInitialPlaneInput_val P table small input]
    exact closedRawBackedLabelledWord_planeInput
      (Q.extend [] [caiFuBinaryCoreSignature table]) source
  exact {
    run := output
    outputSize := PolynomialOutputSize.transport_encoding
      id output (by intro input; rfl) houtput word.outputSize
    polytime := PolytimeComputable.transport_encoding
      id output (by intro input; rfl) houtput word.polytime }

/-- The initial host program computes the initial host code. -/
@[simp] theorem caiFuEQcBinaryInitialHostProgram_run
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    (caiFuEQcBinaryInitialHostProgram P table small).run input =
      caiFuEQcBinaryInitialHostCode P table small input := rfl

/-- The initial closed diagram has exactly the unrestricted raw EQc
source value. The shared finite bound changes no old row value. -/
theorem caiFuEQcBinaryInitialHost_diagramValue
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    (canonicalExtendedHost
      (caiFuBoundedEQcPresentation P
        (caiFuEQcBinarySharedBound P table small input)) []
      [caiFuBinaryCoreSignature table]
      (caiFuEQcBinaryInitialPlaneInput P table small input)).diagramValue =
      caiFuEQcRawValue
        (P.palette.right ++ [caiFuBinaryCoreSignature table]) input := by
  let sig := caiFuBinaryCoreSignature table
  let large := caiFuEQcBinarySharedBound P table small input
  let named := P.extend [] [sig]
  let Q := caiFuBoundedEQcPresentation P large
  let bounded : CaiFuFixedBoundedEQcRawSource named.palette.right large :=
    ⟨input, caiFuEQcBinarySharedBound_source_le P table small input⟩
  have hbounded := bounded.toPlaneInput_value named large
  have hcast := caiFuBoundedRightExtensionPlaneCastProgram_value
    P large sig (bounded.toPlaneInput named large)
  rw [canonicalExtendedHost_diagramValue]
  change planarHolantTarget (Q.extend [] [sig])
      ((caiFuBoundedRightExtensionPlaneCastProgram P large sig).run
        (bounded.toPlaneInput named large)) = _
  exact hcast.trans hbounded

end SymPlGH.Bridge
