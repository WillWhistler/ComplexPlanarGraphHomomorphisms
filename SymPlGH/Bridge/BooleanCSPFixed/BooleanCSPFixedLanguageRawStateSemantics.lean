module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRawStateStep
public import SymPlGH.Bridge.Gadget.GadgetFactorFoldInvariant

/-!
# Semantic comparison for raw numeric copy-fold states

The raw anchor is only a positive input for the physically evaluated
idle branch. The public step uses the current host when it has a
foreign label and leaves it fixed after the count reaches zero.
Consequently one checked interpretation of the initial current graph
determines a single semantic guarded fold for every raw prefix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- For a fixed checked interpretation of the current graph, the raw
guarded step agrees with the semantic guarded step. Its physically
carried anchor may have a different witness; the anchor is not the
public selected host in the positive or idle branch. -/
theorem rawNumericGuardedStepProgram_current_semantic
    (input : RawNumericAnchoredHost P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (current : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []))
    (hcurrent : input.val.2 =
      RawNumericCertifiedHost.ofSemantic
        P language code hwell numbering current)
    (semanticAnchor : PositiveClosedPaletteHost P
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)) []) :
    let problem := code.denoteWeighted language hwell
    let canonical := rawInstanceRowMajorNumbering
      language code hwell numbering
    let family :=
      (resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
        P problem canonical
    let semantic := (guardedStepProgram P
      (booleanDirectCopySignatures problem canonical) [] family).run
        (semanticAnchor, current)
    (rawNumericGuardedStepProgram P language resource
      signatureEncoding).run input =
      (RawNumericCertifiedHost.ofSemantic
        P language code hwell numbering semantic.1, semantic.2) := by
  dsimp only
  let problem := code.denoteWeighted language hwell
  let canonical := rawInstanceRowMajorNumbering
    language code hwell numbering
  let family :=
    (resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
      P problem canonical
  by_cases hpositive :
      0 < foreignVertexCount P.palette input.val.2.val.2
  · have hpositive' :
        0 < foreignVertexCount P.palette current.code := by
      simpa only [hcurrent, RawNumericCertifiedHost.ofSemantic] using hpositive
    have hpacket :
        (⟨input.val.2, hpositive⟩ :
          RawNumericCertifiedPositiveHost P language) =
        RawNumericCertifiedPositiveHost.ofSemantic
          P language code hwell numbering current hpositive' := by
      apply Subtype.ext
      exact hcurrent
    rw [rawNumericGuardedStepProgram_run,
      RawNumericAnchoredHost.guardedStep_positive
        P language resource signatureEncoding input hpositive,
      hpacket]
    rw [rawNumericFirstForeignUpdateProgram_semantic]
    rw [rawNumericSelectedUpdateProgram_semantic]
    rw [guardedStepProgram_pos P
      (booleanDirectCopySignatures problem canonical) [] family
      (semanticAnchor, current) hpositive']
    rfl
  · have hzero :
        foreignVertexCount P.palette input.val.2.val.2 = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    have hzero' :
        foreignVertexCount P.palette current.code = 0 := by
      simpa only [hcurrent, RawNumericCertifiedHost.ofSemantic] using hzero
    rw [rawNumericGuardedStepProgram_run,
      RawNumericAnchoredHost.guardedStep_zero
        P language resource signatureEncoding input hzero]
    rw [guardedStepProgram_zero P
      (booleanDirectCopySignatures problem canonical) [] family
      (semanticAnchor, current) hzero']
    rw [hcurrent]

/-- One unit driver marker invokes one guarded raw state step. -/
noncomputable def rawNumericAnchoredMarkerStepProgram :
    Program (RawNumericAnchoredHost P language × Unit)
      (RawNumericAnchoredHost P language)
      (prodBitEncoding
        (rawNumericAnchoredHostBitEncoding P language)
        unitBitEncoding)
      (rawNumericAnchoredHostBitEncoding P language) :=
  (rawNumericAnchoredStateStepProgram P language resource
    signatureEncoding).comp
      (projectFirst
        (rawNumericAnchoredHostBitEncoding P language)
        unitBitEncoding)

/-- The anchored marker step program performs one anchored step. -/
@[simp] theorem rawNumericAnchoredMarkerStepProgram_run
    (input : RawNumericAnchoredHost P language) (marker : Unit) :
    (rawNumericAnchoredMarkerStepProgram P language resource
      signatureEncoding).run (input, marker) =
      input.step P language resource signatureEncoding := rfl

/-- Every physically driven raw prefix has the same current graph as
one fixed semantic guarded fold chosen from the initial current host.
The scalar factor list is arbitrary because it does not change the
host component. -/
theorem rawNumericStateAfter_current_semantic
    (initial : RawNumericAnchoredHost P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (current : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []))
    (hcurrent : initial.val.2 =
      RawNumericCertifiedHost.ofSemantic
        P language code hwell numbering current)
    (semanticAnchor : PositiveClosedPaletteHost P
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)) [])
    (factors : List P.K) (markers : List Unit) :
    let problem := code.denoteWeighted language hwell
    let canonical := rawInstanceRowMajorNumbering
      language code hwell numbering
    let family :=
      (resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
        P problem canonical
    (stateAfter
      (rawNumericAnchoredMarkerStepProgram P language resource
        signatureEncoding).run initial markers).val.2 =
      RawNumericCertifiedHost.ofSemantic P language code hwell numbering
        (guardedFactorStateAfter P
          (booleanDirectCopySignatures problem canonical) [] family
          ((semanticAnchor, current), factors) markers).1.2 := by
  dsimp only
  let problem := code.denoteWeighted language hwell
  let canonical := rawInstanceRowMajorNumbering
    language code hwell numbering
  let family :=
    (resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
      P problem canonical
  induction markers generalizing initial current factors with
  | nil =>
      exact hcurrent
  | cons marker rest ih =>
      let semantic := (guardedStepProgram P
        (booleanDirectCopySignatures problem canonical) [] family).run
          (semanticAnchor, current)
      have hstep := rawNumericGuardedStepProgram_current_semantic
        P language resource signatureEncoding initial code hwell numbering
        current hcurrent semanticAnchor
      have hnext :
          (initial.step P language resource signatureEncoding).val.2 =
            RawNumericCertifiedHost.ofSemantic
              P language code hwell numbering semantic.1 := by
        exact congrArg Prod.fst hstep
      change
        (stateAfter
          (rawNumericAnchoredMarkerStepProgram P language resource
            signatureEncoding).run
          (initial.step P language resource signatureEncoding)
          rest).val.2 = _
      rw [ih
        (initial.step P language resource signatureEncoding)
        semantic.1 hnext (semantic.2⁻¹ :: factors)]
      rfl

end SymPlGH.Bridge
