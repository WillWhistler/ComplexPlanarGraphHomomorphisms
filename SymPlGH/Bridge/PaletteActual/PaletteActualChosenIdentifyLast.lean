module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedInverseCurlLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedRouteLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalIdentifyLastCode

/-!
# Chosen palette labels for one physical equality identification

The literal one-pair shrinker composes a chosen diagonal with the
fixed weighted crossing, traces its last wire, and composes the
fixed inverse curl. The resulting actual gadget has the concatenated
label row of precisely those three nonidentity resources.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem

variable {F : Type} [Field F] {d : ℕ}

/-- The routing resources give a chosen operator identifying the last two ports. -/
theorem FixedActualCSPRoutingResources.exists_chosenIdentifyLast
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (diagonal : ChosenActualFixedWidthOperator palette (left + 2)) :
    ∃ final : ChosenActualFixedWidthOperator palette (left + 1),
      ∃ inverseCurl : ActualPaletteFixedWidthOperator palette (left + 1),
        (actualFixedInverseCurlWriter palette signatureEncoding
          R.inverseCurl).run left = inverseCurl.asAnyWidth ∧
        (actualIdentifyLastCode palette signatureEncoding left
          R.crossing.val R.crossing.property diagonal.actual
          inverseCurl).asAnyWidth = final.actual.asAnyWidth ∧
        final.labelWords =
          diagonal.labelWords ++ R.chosenCrossing.labelWords ++
            R.chosenInverseCurl.labelWords := by
  obtain ⟨curl, hcurl, hcurlLabels⟩ :=
    R.exists_chosenInverseCurlAtWidth signatureEncoding left
  let wide := R.chosenCanonicalAdjacent signatureEncoding
    (left + 1) (Fin.last left)
  have hwide : wide.actual =
      actualAdjacentLastCode palette signatureEncoding left
        R.crossing.val R.crossing.property := by
    have h := R.chosenCanonicalAdjacent_actual signatureEncoding
      (left + 1) (Fin.last left)
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
  let final :=
    ((diagonal.verticalCompose wide).partialTraceLast).verticalCompose curl
  refine ⟨final, curl.actual, hcurl, ?_, ?_⟩
  · apply Subtype.ext
    apply Sigma.mk.inj_iff.mpr
    constructor
    · rfl
    apply heq_of_eq
    rw [ChosenActualFixedWidthOperator.verticalCompose_actual]
    change (actualIdentifyLastCode palette signatureEncoding left
      R.crossing.val R.crossing.property diagonal.actual
      curl.actual).val =
      OrderedGadget.verticalCompose
        ((diagonal.verticalCompose wide).actual.val.partialTraceLast)
        curl.actual.val
    rw [ChosenActualFixedWidthOperator.verticalCompose_actual]
    rw [hwide]
    rfl
  · rw [ChosenActualFixedWidthOperator.verticalCompose_labelWords,
      ChosenActualFixedWidthOperator.partialTraceLast_labelWords,
      ChosenActualFixedWidthOperator.verticalCompose_labelWords,
      R.chosenCanonicalAdjacent_labelWords, hcurlLabels]

end SymPlGH.Bridge
