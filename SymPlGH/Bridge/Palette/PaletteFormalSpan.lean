module

public import SymPlGH.Bridge.Palette.PaletteFormalBoundary

/-!
# Free formal diagrams and the two evaluated spans

The same labelled planar diagrams generate a free vector space. Each of
two same-arity palette interpretations gives a surjective linear map
onto the span of its actual boundary tensors. This does not promote an
arbitrary span element to an actual diagram.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d n : ℕ}
variable (first second : Palette F d) (colour : Fin n → Bool)

/-- Formal finite linear combinations of actual labelled planar diagrams. -/
abbrev formalBoundarySpace : Type _ :=
  PaletteFormalBoundary first colour →₀ F

/-- The linear span of actual planar values at a typed boundary. -/
abbrev paletteBoundarySpan (palette : Palette F d)
    (colour : Fin n → Bool) : Type _ :=
  Submodule.span F (actualBoundaryValues palette n colour)

/-- Evaluate the free diagram space in the source palette's actual span. -/
noncomputable def formalSourceEval :
    formalBoundarySpace first colour →ₗ[F]
      paletteBoundarySpan first colour :=
  (Finsupp.linearCombination F
    (PaletteFormalBoundary.sourceValue (first := first)
      (colour := colour))).codRestrict
      (Submodule.span F (actualBoundaryValues first n colour))
      (by
        intro combination
        have hrange :
            (Finsupp.linearCombination F
              (PaletteFormalBoundary.sourceValue (first := first)
                (colour := colour))) combination ∈
              (Finsupp.linearCombination F
                (PaletteFormalBoundary.sourceValue (first := first)
                  (colour := colour))).range :=
          ⟨combination, rfl⟩
        rw [Finsupp.range_linearCombination,
          PaletteFormalBoundary.range_sourceValue] at hrange
        exact hrange)

/-- Evaluate the same formal diagrams under a second palette. -/
noncomputable def formalTargetEval
    (hprofile : SamePaletteArityProfile first second) :
    formalBoundarySpace first colour →ₗ[F]
      paletteBoundarySpan second colour :=
  (Finsupp.linearCombination F
    (PaletteFormalBoundary.targetValue (first := first)
      (colour := colour) second)).codRestrict
      (Submodule.span F (actualBoundaryValues second n colour))
      (by
        intro combination
        have hrange :
            (Finsupp.linearCombination F
              (PaletteFormalBoundary.targetValue (first := first)
                (colour := colour) second)) combination ∈
              (Finsupp.linearCombination F
                (PaletteFormalBoundary.targetValue (first := first)
                  (colour := colour) second)).range :=
          ⟨combination, rfl⟩
        rw [Finsupp.range_linearCombination,
          PaletteFormalBoundary.range_targetValue second hprofile] at hrange
        exact hrange)

/-- The source evaluation of a single formal diagram is its value. -/
@[simp] theorem formalSourceEval_single
    (diagram : PaletteFormalBoundary first colour) :
    formalSourceEval first colour (Finsupp.single diagram 1) =
      (⟨diagram.sourceValue,
        Submodule.subset_span diagram.sourceValue_mem⟩ :
        paletteBoundarySpan first colour) := by
  apply Subtype.ext
  simp [formalSourceEval]

/-- The target evaluation of a single formal diagram is its value in the second palette. -/
@[simp] theorem formalTargetEval_single
    (hprofile : SamePaletteArityProfile first second)
    (diagram : PaletteFormalBoundary first colour) :
    formalTargetEval first second colour hprofile
        (Finsupp.single diagram 1) =
      (⟨diagram.targetValue second,
        Submodule.subset_span (diagram.targetValue_mem second hprofile)⟩ :
        paletteBoundarySpan second colour) := by
  apply Subtype.ext
  simp [formalTargetEval]

/-- The source evaluation of formal diagrams onto the span of actual values is surjective. -/
theorem formalSourceEval_surjective :
    Function.Surjective (formalSourceEval first colour) := by
  intro value
  have hspan : value.val ∈
      Submodule.span F
        (Set.range (PaletteFormalBoundary.sourceValue
          (first := first) (colour := colour))) := by
    rw [PaletteFormalBoundary.range_sourceValue]
    exact value.property
  rw [← Finsupp.range_linearCombination] at hspan
  obtain ⟨combination, hcombination⟩ := hspan
  exact ⟨combination, Subtype.ext hcombination⟩

/-- Formal target evaluation is surjective for palettes with the same profile. -/
theorem formalTargetEval_surjective
    (hprofile : SamePaletteArityProfile first second) :
    Function.Surjective (formalTargetEval first second colour hprofile) := by
  intro value
  have hspan : value.val ∈
      Submodule.span F
        (Set.range (PaletteFormalBoundary.targetValue
          (first := first) (colour := colour) second)) := by
    rw [PaletteFormalBoundary.range_targetValue second hprofile]
    exact value.property
  rw [← Finsupp.range_linearCombination] at hspan
  obtain ⟨combination, hcombination⟩ := hspan
  exact ⟨combination, Subtype.ext hcombination⟩

end SymPlGH.Bridge
