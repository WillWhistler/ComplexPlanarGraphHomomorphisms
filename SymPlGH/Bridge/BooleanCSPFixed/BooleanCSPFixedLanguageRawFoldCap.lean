module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRawStateSemantics
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyUniformFoldCap

/-!
# Uniform numeric-source cap for the raw Boolean copy fold

The source-wide raw state contains the complete numeric CSP, a positive
anchor, and the current temporary labelled host. Every current-host
prefix matches a semantic guarded fold. The replacement cost is bounded
by the original numeric source bytes, and the temporary palette has
one copy label per physically declared source variable.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Encoding
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

noncomputable abbrev BooleanCSPFixedLanguageRawFoldCap.StateBits :=
  rawNumericAnchoredHostBitEncoding P language
open BooleanCSPFixedLanguageRawFoldCap
private noncomputable abbrev PositiveBits :=
  rawNumericCertifiedPositiveHostBitEncoding P language
private noncomputable abbrev HostBits :=
  rawNumericCertifiedHostBitEncoding P language

private theorem rawStateBits_size
    (state : RawNumericAnchoredHost P language) :
    (StateBits P language).size state =
      2 * (PositiveBits P language).size state.val.1 + 1 +
        (HostBits P language).size state.val.2 := by
  change (prodBitEncoding (PositiveBits P language)
    (HostBits P language)).size state.val = _
  simp only [prodBitEncoding_size]

private theorem rawStateAfter_anchor
    (initial : RawNumericAnchoredHost P language)
    (markers : List Unit) :
    (stateAfter
      (rawNumericAnchoredMarkerStepProgram P language resource
        signatureEncoding).run initial markers).val.1 =
      initial.val.1 := by
  induction markers generalizing initial with
  | nil => rfl
  | cons marker rest ih =>
      change (stateAfter
        (rawNumericAnchoredMarkerStepProgram P language resource
          signatureEncoding).run
        (initial.step P language resource signatureEncoding)
        rest).val.1 = initial.val.1
      rw [ih]
      rfl

private theorem rawStateAfter_source
    (initial : RawNumericAnchoredHost P language)
    (markers : List Unit) :
    (stateAfter
      (rawNumericAnchoredMarkerStepProgram P language resource
        signatureEncoding).run initial markers).val.2.val.1 =
      initial.val.2.val.1 := by
  induction markers generalizing initial with
  | nil => rfl
  | cons marker rest ih =>
      change (stateAfter
        (rawNumericAnchoredMarkerStepProgram P language resource
          signatureEncoding).run
        (initial.step P language resource signatureEncoding)
        rest).val.2.val.1 = initial.val.2.val.1
      rw [ih]
      exact initial.guardedStep_source P language resource
        signatureEncoding

/-- Once no foreign label remains, every raw state prefix is idle. -/
private theorem rawStateAfter_zero
    (initial : RawNumericAnchoredHost P language)
    (hzero : foreignVertexCount P.palette initial.val.2.val.2 = 0)
    (markers : List Unit) :
    stateAfter
      (rawNumericAnchoredMarkerStepProgram P language resource
        signatureEncoding).run initial markers = initial := by
  have hstep : initial.step P language resource signatureEncoding =
      initial := by
    apply Subtype.ext
    change (initial.val.1,
      (initial.guardedStep P language resource signatureEncoding).1) =
      initial.val
    rw [RawNumericAnchoredHost.guardedStep_zero
      P language resource signatureEncoding initial hzero]
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
      change stateAfter
        (rawNumericAnchoredMarkerStepProgram P language resource
          signatureEncoding).run
        (initial.step P language resource signatureEncoding)
        rest = initial
      rw [hstep]
      exact ih

/-- The generic host-size coefficient becomes a fixed degree-twelve
monomial in the physical numeric CSP source length. -/
private theorem numeric_source_host_coefficient_bound
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell)) :
    guardedHostSizeCoefficient P
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)) []
      (printedCopyStructuralSourceCoefficient P resource.copy *
        (RawInstance.complexityBitEncoding.size code + 1)) ≤
      printedCopyGuardedHostCoefficient P resource.copy *
        (RawInstance.complexityBitEncoding.size code + 1) ^ 12 := by
  let n := RawInstance.complexityBitEncoding.size code
  let s := n + 1
  let c := printedCopyStructuralSourceCoefficient P resource.copy
  let l := printedCopyHostLabelCoefficient P
  let q := printedCopyHostShapeCoefficient P resource.copy
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hs3 : 1 ≤ s ^ 3 := Nat.one_le_pow 3 s hs
  have hs4 : 1 ≤ s ^ 4 := Nat.one_le_pow 4 s hs
  have hrows :
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)).length ≤
      n := by
    rw [booleanDirectCopySignatures_length]
    change Fintype.card (Fin code.variableCount) ≤
      RawInstance.complexityBitEncoding.size code
    simpa only [Fintype.card_fin] using
      code.variableCount_le_complexityBitEncoding_size
  have hlabels :
      2 * ((P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []).left.length +
        (P.palette.extend
          (booleanDirectCopySignatures
            (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering)) []).right.length +
        6) + 5 ≤ l * s := by
    simp only [Palette.extend, List.length_append, List.length_nil,
      Nat.add_zero]
    dsimp [l, printedCopyHostLabelCoefficient, s]
    nlinarith
  have hshape : 4 * (c * s) + 5 ≤ (4 * c + 5) * s := by
    nlinarith
  have hq :
      1000 * (4 * (c * s) + 5) ^ 3 + 1 ≤ q * s ^ 3 := by
    calc
      _ ≤ 1000 * ((4 * c + 5) * s) ^ 3 + 1 := by gcongr
      _ = 1000 * (4 * c + 5) ^ 3 * s ^ 3 + 1 := by ring
      _ ≤ q * s ^ 3 := by
        dsimp [q, printedCopyHostShapeCoefficient]
        nlinarith
  have hinner :
      (2 * ((P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []).left.length +
        (P.palette.extend
          (booleanDirectCopySignatures
            (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering)) []).right.length +
        6) + 5) *
        (1000 * (4 * (c * s) + 5) ^ 3 + 1) + 1 ≤
      (l * q + 1) * s ^ 4 := by
    calc
      _ ≤ (l * s) * (q * s ^ 3) + 1 := by gcongr
      _ = (l * q) * s ^ 4 + 1 := by ring
      _ ≤ (l * q + 1) * s ^ 4 := by nlinarith
  change 2001 *
      ((2 * ((P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []).left.length +
        (P.palette.extend
          (booleanDirectCopySignatures
            (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering)) []).right.length +
        6) + 5) *
        (1000 * (4 * (c * s) + 5) ^ 3 + 1) + 1) ^ 3 ≤
      2001 * (l * q + 1) ^ 3 * s ^ 12
  calc
    _ ≤ 2001 * ((l * q + 1) * s ^ 4) ^ 3 := by gcongr
    _ = 2001 * (l * q + 1) ^ 3 * s ^ 12 := by ring

/-- Uniform polynomial envelope for every prefix of a physically
framed raw numeric copy fold. -/
def RawNumericCopyFoldCap (constant exponent : ℕ) : Prop :=
  IntermediateStateSizeBound
    (StateBits P language) unitBitEncoding
    (rawNumericAnchoredMarkerStepProgram P language resource
      signatureEncoding).run
    (monomialMajorant constant exponent)

/-- A fixed degree-twenty-one cap covers every raw state prefix. Its
coefficient depends only on the fixed presentation and copy resource,
while the actual numeric source, anchor, host and driver are all paid
by the input word. -/
theorem raw_numeric_copy_fold_cap :
    RawNumericCopyFoldCap P language resource signatureEncoding
      (printedCopyUniformFoldCoefficient P resource.copy) 21 := by
  intro initial entries consumed remaining hsplit
  let S := StateBits P language
  let E := listBitEncoding unitBitEncoding
  let N := (inputEncoding S unitBitEncoding).size (initial, entries)
  let Q := (N + 1) ^ 21
  let A := printedCopyGuardedHostCoefficient P resource.copy
  let final := stateAfter
    (rawNumericAnchoredMarkerStepProgram P language resource
      signatureEncoding).run initial consumed
  let code := initial.val.2.val.1
  let sourceBits := RawInstance.complexityBitEncoding.size code
  have hN : N + 1 ≤ Q := by
    dsimp [Q]
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 1 ≤ N + 1 by omega) (show 1 ≤ 21 by omega)
  have hinput : N = 2 * S.size initial + 1 + E.size entries := by
    simp only [N, E, prodBitEncoding_size]
  have hstate := rawStateBits_size P language initial
  have hhost :
      (HostBits P language).size initial.val.2 =
        2 * sourceBits + 1 +
          closedLabelledRawBackedBitEncoding.size initial.val.2.val.2 := by
    change (prodBitEncoding RawInstance.complexityBitEncoding
      closedLabelledRawBackedBitEncoding).size initial.val.2.val = _
    simp only [prodBitEncoding_size]
    rfl
  have hsource : sourceBits ≤ N := by
    rw [hstate, hhost] at hinput
    omega
  have hanchor :
      (PositiveBits P language).size initial.val.1 ≤ N := by
    rw [hstate] at hinput
    omega
  have hshape :
      ShapeCode.rawBackedBitEncoding.size
        initial.val.2.val.2.shape ≤ N := by
    have hraw := LabelledCode.rawBackedBitEncoding_size
      closedVertexLabelEncoding initial.val.2.val.2
    rw [hstate, hhost] at hinput
    change closedLabelledRawBackedBitEncoding.size
        initial.val.2.val.2 =
      2 * ShapeCode.rawBackedBitEncoding.size
        initial.val.2.val.2.shape + 1 + _ at hraw
    omega
  have hmarkers : consumed.length ≤ N := by
    have hlength := length_le_listBitEncodingSize
      unitBitEncoding consumed
    change consumed.length ≤ E.size consumed at hlength
    have hlist : E.size consumed ≤ E.size entries := by
      change (listBitEncoding unitBitEncoding).size consumed ≤
        (listBitEncoding unitBitEncoding).size entries
      rw [hsplit]
      simpa using listBitEncoding_size_take_le unitBitEncoding
        (consumed ++ remaining) consumed.length
    omega
  have hcurrentGraph :
      closedLabelledRawBackedBitEncoding.size final.val.2.val.2 ≤
        (512 * A) * Q := by
    by_cases hzero :
        foreignVertexCount P.palette initial.val.2.val.2 = 0
    · have hidle := rawStateAfter_zero P language resource
        signatureEncoding initial hzero consumed
      change final = initial at hidle
      rw [hidle]
      rw [hstate, hhost] at hinput
      have hA : 1 ≤ A := by
        have hp : 1 ≤ (printedCopyHostLabelCoefficient P *
            printedCopyHostShapeCoefficient P resource.copy + 1) ^ 3 :=
          Nat.one_le_pow 3 _ (by omega)
        dsimp [A, printedCopyGuardedHostCoefficient]
        omega
      nlinarith
    · rcases initial.val.2.property with
        ⟨hwell, numbering, semantic, hcode⟩
      let canonical := rawInstanceRowMajorNumbering
        language code hwell numbering
      let family :=
        (resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
          P (code.denoteWeighted language hwell) canonical
      have hcurrent : initial.val.2 =
          RawNumericCertifiedHost.ofSemantic
            P language code hwell numbering semantic := by
        apply Subtype.ext
        exact Prod.ext rfl hcode.symm
      have hpositive :
          0 < foreignVertexCount P.palette semantic.code := by
        rw [hcode]
        exact Nat.pos_of_ne_zero hzero
      let semanticAnchor : PositiveClosedPaletteHost P
          (booleanDirectCopySignatures
            (code.denoteWeighted language hwell) canonical) [] :=
        ⟨semantic, hpositive⟩
      have hsem := rawNumericStateAfter_current_semantic
        P language resource signatureEncoding initial code hwell numbering
        semantic hcurrent semanticAnchor [] consumed
      have hcurrentCode :
          final.val.2.val.2 =
            (guardedFactorStateAfter P
              (booleanDirectCopySignatures
                (code.denoteWeighted language hwell) canonical) [] family
              ((semanticAnchor, semantic), []) consumed).1.2.code := by
        exact congrArg (fun host : RawNumericCertifiedHost P language =>
          host.val.2) hsem
      have hstruct : family.StructuralBound P
          (booleanDirectCopySignatures
            (code.denoteWeighted language hwell) canonical) []
          (printedCopyStructuralSourceCoefficient P resource.copy *
            (sourceBits + 1)) := by
        exact rawInstanceCopyFamily_structuralBound_sourceBits
          P language resource code hwell numbering
      have hraw := guardedFactorStateAfter_rawBitSize_le P
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell) canonical) [] family
        (printedCopyStructuralSourceCoefficient P resource.copy *
          (sourceBits + 1)) hstruct
        ((semanticAnchor, semantic), []) consumed
      rw [← hcurrentCode] at hraw
      have hcoefficient :
          guardedHostSizeCoefficient P
            (booleanDirectCopySignatures
              (code.denoteWeighted language hwell) canonical) []
            (printedCopyStructuralSourceCoefficient P resource.copy *
              (sourceBits + 1)) ≤ A * (N + 1) ^ 12 := by
        calc
          _ ≤ A * (sourceBits + 1) ^ 12 :=
            numeric_source_host_coefficient_bound
              P language resource code hwell numbering
          _ ≤ A * (N + 1) ^ 12 := by gcongr
      have hargument :
          ShapeCode.rawBackedBitEncoding.size semantic.code.shape +
            consumed.length + 1 ≤ 2 * (N + 1) := by
        rw [hcode]
        omega
      calc
        _ ≤ guardedHostSizeCoefficient P
          (booleanDirectCopySignatures
            (code.denoteWeighted language hwell) canonical) []
          (printedCopyStructuralSourceCoefficient P resource.copy *
            (sourceBits + 1)) *
          (ShapeCode.rawBackedBitEncoding.size semantic.code.shape +
            consumed.length + 1) ^ 9 := hraw
        _ ≤ (A * (N + 1) ^ 12) *
          (2 * (N + 1)) ^ 9 := by gcongr
        _ = (512 * A) * Q := by
          dsimp [Q]
          ring
  have hretainAnchor := rawStateAfter_anchor P language resource
    signatureEncoding initial consumed
  have hretainSource := rawStateAfter_source P language resource
    signatureEncoding initial consumed
  have hfinalState := rawStateBits_size P language final
  have hfinalHost :
      (HostBits P language).size final.val.2 =
        2 * sourceBits + 1 +
          closedLabelledRawBackedBitEncoding.size final.val.2.val.2 := by
    change (prodBitEncoding RawInstance.complexityBitEncoding
      closedLabelledRawBackedBitEncoding).size final.val.2.val = _
    rw [prodBitEncoding_size, hretainSource]
  rw [hretainAnchor, hfinalHost] at hfinalState
  change S.size final ≤ _
  rw [monomialMajorant_eval]
  change S.size final ≤ (512 * A + 6) * Q
  rw [hfinalState]
  have hbase :
      2 * (PositiveBits P language).size initial.val.1 + 1 +
        (2 * sourceBits + 1) ≤ 4 * N + 2 := by omega
  have hsmall : 4 * N + 2 ≤ 6 * Q := by omega
  have hsum : (512 * A) * Q + 6 * Q =
      (512 * A + 6) * Q := by ring
  omega

end SymPlGH.Bridge
