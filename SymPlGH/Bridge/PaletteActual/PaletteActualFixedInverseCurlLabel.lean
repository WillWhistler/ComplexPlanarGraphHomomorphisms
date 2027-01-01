module

public import SymPlGH.Bridge.PaletteActual.PaletteActualChosenPartialTraceLast
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPResources
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedInverseCurlWriter
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedAdjacentLabel

/-!
# Fixed chosen labels for every padded inverse curl

The fixed one-wire inverse-curl resource is placed after a unary
number of identity wires. Its palette-label row is independent of
that width and is printed once from the fixed compiler resource.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- The chosen labels of a padded inverse curl. -/
noncomputable def FixedActualCSPRoutingResources.chosenInverseCurl
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) :
    ChosenActualFixedWidthOperator palette 1 := by
  let cert := Classical.choose R.inverseCurl.property.2
  exact {
    actual := R.inverseCurl
    certificate := cert
    standard := Classical.choose_spec R.inverseCurl.property.2 }

/-- Exact chosen labels of the physically printed padded inverse
curl. No new labels come from its left identity wires. -/
theorem FixedActualCSPRoutingResources.exists_chosenInverseCurlAtWidth
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ) :
    ∃ wide : ChosenActualFixedWidthOperator palette (left + 1),
      (actualFixedInverseCurlWriter palette signatureEncoding
        R.inverseCurl).run left = wide.actual.asAnyWidth ∧
      wide.labelWords = R.chosenInverseCurl.labelWords := by
  let identityCert := PaletteFlagGadget.identity palette left
  let curlCert := R.chosenInverseCurl.certificate
  let cert := identityCert.horizontalJuxtapose curlCert
  have hstandard : cert.IsStandard :=
    PaletteFlagGadget.isStandard_horizontalJuxtapose
      identityCert curlCert
      (PaletteFlagGadget.identity_isStandard palette left)
      R.chosenInverseCurl.standard
  let output := (actualFixedInverseCurlWriter palette
    signatureEncoding R.inverseCurl).run left
  have hval : output.val =
      (⟨left + 1,
        (OrderedGadget.identity F d left).horizontalJuxtapose
          R.inverseCurl.val⟩ : AnyWidthOperator F d) :=
    actualFixedInverseCurlWriter_run_val palette
      signatureEncoding R.inverseCurl left
  have hallowed :
      (OrderedGadget.identity F d left).horizontalJuxtapose
        R.inverseCurl.val ∈
      (paletteRectangularGadgetClass palette).allowed
        (left + 1) (left + 1) := by
    have h := output.property
    rw [hval] at h
    exact h
  let wide : ChosenActualFixedWidthOperator palette (left + 1) := {
    actual := ⟨_, hallowed⟩
    certificate := cert
    standard := hstandard }
  refine ⟨wide, ?_, ?_⟩
  · apply Subtype.ext
    exact hval
  · change LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        curlCert.labelledCode
    rw [PaletteFlagGadget.horizontalJuxtapose_labelWords,
      paletteIdentity_labelWords_empty, List.nil_append]

end SymPlGH.Bridge
