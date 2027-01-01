module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedLabelWord
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPResources
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthAdjacentGeneratorMachine
public import SymPlGH.Diagram.OrderedGadgetAnyWidthIdentitySize

/-!
# Fixed palette labels for source-paid adjacent crossings

A fixed chosen certificate for the two-wire crossing is a compile-time
resource. Identity padding contributes no vertices, so the physical
adjacent crossing at any slot has exactly those chosen labels. This is
the first local label-word calculation needed by the bare public CSP
official-query compiler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {F : Type} [Field F] {d : ℕ}

/-- The canonical palette identity has an empty chosen vertex-label
word at every physical width. -/
theorem paletteIdentity_labelWords_empty
    (palette : Palette F d) (width : ℕ) :
    LabelledCode.encodedWords closedVertexLabelEncoding
      (PaletteFlagGadget.identity palette width).labelledCode = [] := by
  have h := OrderedGadget.identity_vertexCount (R := F) (d := d) width
  apply List.length_eq_zero_iff.mp
  simpa only [LabelledCode.encodedWords, List.length_ofFn,
    PaletteFlagGadget.labelledCode] using h

/-- One chosen certificate for the fixed direct two-wire crossing.
The choice is made once from the finite fixed resource bundle. -/
noncomputable def FixedActualCSPRoutingResources.chosenCrossing
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) :
    ChosenActualFixedWidthOperator palette 2 := by
  let cert := Classical.choose R.crossing.property.2
  exact {
    actual := R.crossing
    certificate := cert
    standard := Classical.choose_spec R.crossing.property.2 }

/-- The physical adjacent-generator writer admits a chosen standard
palette certificate whose vertex-label row is the supplied local
crossing row, with no extra label data in the public slot/width input. -/
theorem exists_chosenAdjacentCrossing
    {palette : Palette F d}
    (crossing : ChosenActualFixedWidthOperator palette 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left right : ℕ) :
    ∃ adjacent : ChosenActualFixedWidthOperator palette
        ((left + 2) + right),
      (actualPaletteAdjacentGeneratorProgramRawBacked palette
        signatureEncoding).run
          ((left, right), crossing.actual.asAnyWidth) =
        adjacent.actual.asAnyWidth ∧
      adjacent.labelWords = crossing.labelWords := by
  let leftCert := PaletteFlagGadget.identity palette left
  let crossingCert := crossing.certificate
  let rightCert := PaletteFlagGadget.identity palette right
  let firstCert := leftCert.horizontalJuxtapose crossingCert
  let cert := firstCert.horizontalJuxtapose rightCert
  have hleft : leftCert.IsStandard :=
    PaletteFlagGadget.identity_isStandard palette left
  have hfirst : firstCert.IsStandard :=
    PaletteFlagGadget.isStandard_horizontalJuxtapose
      leftCert crossingCert hleft crossing.standard
  have hcert : cert.IsStandard :=
    PaletteFlagGadget.isStandard_horizontalJuxtapose
      firstCert rightCert hfirst
      (PaletteFlagGadget.identity_isStandard palette right)
  let output := (actualPaletteAdjacentGeneratorProgramRawBacked
    palette signatureEncoding).run
      ((left, right), crossing.actual.asAnyWidth)
  have hval : output.val =
      (⟨(left + 2) + right,
        ((OrderedGadget.identity F d left).horizontalJuxtapose
          crossing.actual.val).horizontalJuxtapose
            (OrderedGadget.identity F d right)⟩ :
        AnyWidthOperator F d) := by
    exact actualPaletteAdjacentGeneratorProgramRawBacked_run_val
      palette signatureEncoding left right crossing.actual.asAnyWidth
  have hallowed :
      ((OrderedGadget.identity F d left).horizontalJuxtapose
        crossing.actual.val).horizontalJuxtapose
          (OrderedGadget.identity F d right) ∈
        (paletteRectangularGadgetClass palette).allowed
          ((left + 2) + right) ((left + 2) + right) := by
    have h := output.property
    rw [hval] at h
    exact h
  let adjacent : ChosenActualFixedWidthOperator palette
      ((left + 2) + right) := {
    actual := ⟨_, hallowed⟩
    certificate := cert
    standard := hcert }
  refine ⟨adjacent, ?_, ?_⟩
  · apply Subtype.ext
    exact hval
  · change LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        crossingCert.labelledCode
    rw [PaletteFlagGadget.horizontalJuxtapose_labelWords,
      PaletteFlagGadget.horizontalJuxtapose_labelWords,
      paletteIdentity_labelWords_empty,
      paletteIdentity_labelWords_empty]
    simp

/-- The fixed direct crossing bundle supplies the generic chosen
adjacent label theorem. -/
theorem FixedActualCSPRoutingResources.exists_chosenAdjacentCrossing
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left right : ℕ) :
    ∃ adjacent : ChosenActualFixedWidthOperator palette
        ((left + 2) + right),
      (actualPaletteAdjacentGeneratorProgramRawBacked palette
        signatureEncoding).run
          ((left, right), R.crossing.asAnyWidth) =
        adjacent.actual.asAnyWidth ∧
      adjacent.labelWords = R.chosenCrossing.labelWords :=
  SymPlGH.Bridge.exists_chosenAdjacentCrossing R.chosenCrossing
    signatureEncoding left right

end SymPlGH.Bridge
