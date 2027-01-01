module

public import SymPlGH.Bridge.Palette.PaletteVisibleRotation
public import SymPlGH.Bridge.Palette.PaletteClosedValueComparison

/-!
# Rotation of a marked visible palette comparison

The common formal boundary space used in a two-palette comparison gives
the second palette a different *formal context type* than its own source
construction. Both nevertheless test exactly the same actual contexts.
We identify these two quotient presentations, then show that the
closed-value comparison commutes with cyclic rotation of marks.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram

variable {F : Type} [Field F] {d n : ℕ}

/-- The target formal closure tests exactly the actual legal contexts
of the second palette. -/
theorem formalTargetClosure_ker_iff_actual
    (first second : Palette F d)
    (hprofile : SamePaletteArityProfile first second)
    (word : Fin n → Bool)
    (x : paletteBoundarySpan second word) :
    x ∈ (formalTargetClosure first second word hprofile).ker ↔
      ∀ context,
        context ∈ actualBoundaryValues second n
          (oppositeReversedWord word) →
        reversedBoundaryPairing n x.val context = 0 := by
  constructor
  · intro hx context hcontext
    obtain ⟨diagram, rfl⟩ :=
      (PaletteFormalBoundary.range_targetValue
        (first := first) (colour := oppositeReversedWord word)
        second hprofile).symm ▸ hcontext
    have hzero := LinearMap.mem_ker.mp hx
    have hmark := congrArg
      (fun close => close (Finsupp.single diagram 1)) hzero
    simpa [formalTargetClosure, formalTargetContextEval,
      closureAgainstFormalContexts] using hmark
  · intro hcontext
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro context
    have hspan : Submodule.span F
        (actualBoundaryValues second n
          (oppositeReversedWord word)) ≤
        (reversedBoundaryPairingRight n x.val).ker := by
      apply Submodule.span_le.mpr
      intro value hvalue
      exact LinearMap.mem_ker.mpr (hcontext value hvalue)
    have hy : formalTargetContextEval first second word hprofile context ∈
        Submodule.span F
          (actualBoundaryValues second n
            (oppositeReversedWord word)) := by
      exact (formalTargetEval first second
        (oppositeReversedWord word) hprofile context).property
    have hzero := LinearMap.mem_ker.mp (hspan hy)
    change reversedBoundaryPairing n x.val
      (formalTargetContextEval first second word hprofile context) = 0
      at hzero
    simpa [formalTargetClosure, closureAgainstFormalContexts] using hzero

/-- The two formal-context presentations of the second palette have
the same visible radical. -/
theorem formalTargetSourceRadical_eq
    (first second : Palette F d)
    (hprofile : SamePaletteArityProfile first second)
    (word : Fin n → Bool) :
    (formalTargetClosure first second word hprofile).ker =
      (formalSourceClosure second word).ker := by
  ext x
  rw [formalTargetClosure_ker_iff_actual first second hprofile word x,
    formalSourceClosure_ker_iff_actual second word x]

/-- Forget which formal generators named the second palette's actual
context span. This is the identity on underlying visible tensor marks. -/
noncomputable def paletteTargetSourceVisibleEquiv
    (first second : Palette F d)
    (hprofile : SamePaletteArityProfile first second)
    (word : Fin n → Bool) :
    evaluatedVisible (formalTargetClosure first second word hprofile) ≃ₗ[F]
      evaluatedVisible (formalSourceClosure second word) := by
  let sourceRadical := (formalTargetClosure first second word hprofile).ker
  let targetRadical := (formalSourceClosure second word).ker
  have hrad : Submodule.map (LinearEquiv.refl F
      (paletteBoundarySpan second word)).toLinearMap sourceRadical =
      targetRadical := by
    change Submodule.map (LinearMap.id) sourceRadical = targetRadical
    rw [Submodule.map_id]
    exact
      formalTargetSourceRadical_eq first second hprofile word
  exact Submodule.Quotient.equiv sourceRadical targetRadical
    (LinearEquiv.refl F _) hrad

/-- For palettes with the same arity profile, the visible comparison equivalence sends the class of
    `x` to the class of `x`. -/
@[simp] theorem paletteTargetSourceVisibleEquiv_mark
    (first second : Palette F d)
    (hprofile : SamePaletteArityProfile first second)
    (word : Fin n → Bool)
    (x : paletteBoundarySpan second word) :
    paletteTargetSourceVisibleEquiv first second hprofile word
      (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
  unfold paletteTargetSourceVisibleEquiv
  simp only [Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  rfl

/-- Closed Holant agreement compares the two palettes' intrinsic
visible spaces, preserving each common labelled diagram mark. -/
noncomputable def paletteIntrinsicVisibleEquivOfHolantAgreement
    (first second : Palette F d)
    (hprofile : SamePaletteArityProfile first second)
    (hraw : ∀ raw : RawCode, raw.WellFormed first → raw.IsPlane →
      holant first raw = holant second raw)
    (word : Fin n → Bool) :
    evaluatedVisible (formalSourceClosure first word) ≃ₗ[F]
      evaluatedVisible (formalSourceClosure second word) :=
  (paletteVisibleEquivOfHolantAgreement first second hprofile hraw word).trans
    (paletteTargetSourceVisibleEquiv first second hprofile word)

/-- The visible comparison equivalence of two palettes with the same planar Holant values sends the
    mark of a diagram to its mark. -/
@[simp] theorem paletteIntrinsicVisibleEquivOfHolantAgreement_mark
    (first second : Palette F d)
    (hprofile : SamePaletteArityProfile first second)
    (hraw : ∀ raw : RawCode, raw.WellFormed first → raw.IsPlane →
      holant first raw = holant second raw)
    (word : Fin n → Bool)
    (diagram : PaletteFormalBoundary first word) :
    paletteIntrinsicVisibleEquivOfHolantAgreement
        first second hprofile hraw word
        (Submodule.Quotient.mk
          (formalSourceEval first word (Finsupp.single diagram 1))) =
      Submodule.Quotient.mk
        (formalTargetEval first second word hprofile
          (Finsupp.single diagram 1)) := by
  change paletteTargetSourceVisibleEquiv first second hprofile word
      (paletteVisibleEquivOfHolantAgreement first second hprofile hraw word
        (Submodule.Quotient.mk
          (formalSourceEval first word (Finsupp.single diagram 1)))) = _
  rw [paletteVisibleEquivOfHolantAgreement_mark]
  exact paletteTargetSourceVisibleEquiv_mark first second hprofile word _

end SymPlGH.Bridge
