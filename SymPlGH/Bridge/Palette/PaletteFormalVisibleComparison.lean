module

public import SymPlGH.Bridge.Palette.PaletteFormalSpan
public import SymPlGH.Core.MarkedVisibleComparison

/-!
# Marked visible comparison for two ordinary palettes

Two same-arity palette interpretations evaluate one common free space
of labelled planar boundary diagrams onto their respective actual
tensor spans. If every marked diagram has the same value in each
specified closing context, their visible spans are canonically
equivalent. Closure compatibility, a legal context map agreeing with
closed Holant values, is an explicit hypothesis here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d n : ℕ}
variable (first second : Palette F d) (colour : Fin n → Bool)
variable (hprofile : SamePaletteArityProfile first second)
variable {C : Type} [AddCommGroup C] [Module F C]
variable (closeFirst : paletteBoundarySpan first colour →ₗ[F] C →ₗ[F] F)
variable (closeSecond : paletteBoundarySpan second colour →ₗ[F] C →ₗ[F] F)

/-- Equality on actual labelled marks extends by linearity to every
formal finite linear combination. -/
theorem formalClosure_eq_of_marks_eq
    (hmark : ∀ diagram : PaletteFormalBoundary first colour,
      closeFirst (formalSourceEval first colour
        (Finsupp.single diagram 1)) =
      closeSecond (formalTargetEval first second colour hprofile
        (Finsupp.single diagram 1))) :
    closeFirst.comp (formalSourceEval first colour) =
      closeSecond.comp (formalTargetEval first second colour hprofile) := by
  apply Finsupp.lhom_ext'
  intro diagram
  apply LinearMap.ext_ring
  simpa only [LinearMap.comp_apply, Finsupp.lsingle_apply] using
    hmark diagram

/-- The concrete marked visible equivalence at one ordered boundary
word, conditional only on equality of its legal closed-context values. -/
noncomputable def paletteFormalVisibleEquiv
    (hmark : ∀ diagram : PaletteFormalBoundary first colour,
      closeFirst (formalSourceEval first colour
        (Finsupp.single diagram 1)) =
      closeSecond (formalTargetEval first second colour hprofile
        (Finsupp.single diagram 1))) :
    evaluatedVisible closeFirst ≃ₗ[F] evaluatedVisible closeSecond :=
  interpretedVisibleEquiv
    (formalSourceEval first colour) closeFirst
    (formalTargetEval first second colour hprofile) closeSecond
    (formalSourceEval_surjective first colour)
    (formalTargetEval_surjective first second colour hprofile)
    (by
      intro combination context
      have h := formalClosure_eq_of_marks_eq first second colour hprofile
        closeFirst closeSecond hmark
      exact LinearMap.congr_fun (LinearMap.congr_fun h combination) context)

/-- The equivalence maps each individual formal diagram's visible
source mark to its target mark. -/
@[simp] theorem paletteFormalVisibleEquiv_mark
    (hmark : ∀ diagram : PaletteFormalBoundary first colour,
      closeFirst (formalSourceEval first colour
        (Finsupp.single diagram 1)) =
      closeSecond (formalTargetEval first second colour hprofile
        (Finsupp.single diagram 1)))
    (diagram : PaletteFormalBoundary first colour) :
    paletteFormalVisibleEquiv first second colour hprofile
        closeFirst closeSecond hmark
        (Submodule.Quotient.mk
          (formalSourceEval first colour
            (Finsupp.single diagram 1))) =
      Submodule.Quotient.mk
        (formalTargetEval first second colour hprofile
          (Finsupp.single diagram 1)) :=
  interpretedVisibleEquiv_mark
    (formalSourceEval first colour) closeFirst
    (formalTargetEval first second colour hprofile) closeSecond
    (formalSourceEval_surjective first colour)
    (formalTargetEval_surjective first second colour hprofile)
    (by
      intro combination context
      have h := formalClosure_eq_of_marks_eq first second colour hprofile
        closeFirst closeSecond hmark
      exact LinearMap.congr_fun (LinearMap.congr_fun h combination) context)
    (Finsupp.single diagram 1)

end SymPlGH.Bridge
