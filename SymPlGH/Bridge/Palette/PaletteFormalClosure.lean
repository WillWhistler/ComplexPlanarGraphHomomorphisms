module

public import SymPlGH.Bridge.Palette.PaletteFormalVisibleComparison
public import SymPlGH.Core.Finite.FiniteBoundaryPairing

/-!
# Ordinary closure against formal palette contexts

A source boundary word pairs with the reverse-order opposite-colour
word. Each formal context evaluates in the same palette, and the
finite reversed-boundary contraction gives a linear closing map on
the span of actual values. Pairwise agreement of those closed scalars
on actual labelled diagrams implies a mark-preserving visible
equivalence. Establishing that each algebraic pairing is the value of
a *planar* closed palette gadget is a separate geometric obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d n : ℕ}
variable (first second : Palette F d) (colour : Fin n → Bool)

/-- The context's port `i` faces the source's port `rev i`. -/
def oppositeReversedWord : Fin n → Bool :=
  fun i => !colour (Fin.rev i)

/-- Evaluate a formal context into the ambient tensor space. -/
noncomputable def formalSourceContextEval :
    formalBoundarySpace first (oppositeReversedWord colour) →ₗ[F]
      boundaryTensor (F := F) (d := d) n :=
  (Submodule.span F
    (actualBoundaryValues first n (oppositeReversedWord colour))).subtype.comp
      (formalSourceEval first (oppositeReversedWord colour))

/-- The linear map evaluating formal contexts under the target palette. -/
noncomputable def formalTargetContextEval
    (hprofile : SamePaletteArityProfile first second) :
    formalBoundarySpace first (oppositeReversedWord colour) →ₗ[F]
      boundaryTensor (F := F) (d := d) n :=
  (Submodule.span F
    (actualBoundaryValues second n (oppositeReversedWord colour))).subtype.comp
      (formalTargetEval first second
        (oppositeReversedWord colour) hprofile)

/-- Restrict reversed-boundary contraction to a palette span and a
linear evaluator of formal contexts. -/
def closureAgainstFormalContexts
    (span : Submodule F (boundaryTensor (F := F) (d := d) n))
    {Context : Type} [AddCommGroup Context] [Module F Context]
    (evaluateContext : Context →ₗ[F]
      boundaryTensor (F := F) (d := d) n) :
    span →ₗ[F] Context →ₗ[F] F where
  toFun tensor :=
    (reversedBoundaryPairingBilinear n tensor.val).comp evaluateContext
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro context
    change reversedBoundaryPairing n (x.val + y.val)
        (evaluateContext context) =
      reversedBoundaryPairing n x.val (evaluateContext context) +
        reversedBoundaryPairing n y.val (evaluateContext context)
    simpa only [reversedBoundaryPairingBilinear_apply,
      LinearMap.add_apply] using
      LinearMap.congr_fun
        ((reversedBoundaryPairingBilinear n).map_add x.val y.val)
        (evaluateContext context)
  map_smul' := by
    intro scalar x
    apply LinearMap.ext
    intro context
    change reversedBoundaryPairing n (scalar • x.val)
        (evaluateContext context) =
      scalar * reversedBoundaryPairing n x.val
        (evaluateContext context)
    simpa only [reversedBoundaryPairingBilinear_apply,
      LinearMap.smul_apply, smul_eq_mul] using
      LinearMap.congr_fun
        ((reversedBoundaryPairingBilinear n).map_smul scalar x.val)
        (evaluateContext context)

/-- The closure against a formal context is the reversed boundary pairing with the context. -/
@[simp] theorem closureAgainstFormalContexts_apply
    (span : Submodule F (boundaryTensor (F := F) (d := d) n))
    {Context : Type} [AddCommGroup Context] [Module F Context]
    (evaluateContext : Context →ₗ[F]
      boundaryTensor (F := F) (d := d) n)
    (tensor : span) (context : Context) :
    closureAgainstFormalContexts span evaluateContext tensor context =
      reversedBoundaryPairing n tensor.val (evaluateContext context) := rfl

/-- The source palette's algebraic closure against its formal contexts. -/
noncomputable def formalSourceClosure :
    paletteBoundarySpan first colour →ₗ[F]
      formalBoundarySpace first (oppositeReversedWord colour) →ₗ[F] F :=
  closureAgainstFormalContexts
    (Submodule.span F (actualBoundaryValues first n colour))
    (formalSourceContextEval first colour)

/-- The second interpretation uses the same formal context labels. -/
noncomputable def formalTargetClosure
    (hprofile : SamePaletteArityProfile first second) :
    paletteBoundarySpan second colour →ₗ[F]
      formalBoundarySpace first (oppositeReversedWord colour) →ₗ[F] F :=
  closureAgainstFormalContexts
    (Submodule.span F (actualBoundaryValues second n colour))
    (formalTargetContextEval first second colour hprofile)

/-- Equal reversed-boundary contractions of every pair of actual
labelled diagrams imply equal closure maps on every formal context. -/
theorem formalClosures_mark_eq_of_pairing_eq
    (hprofile : SamePaletteArityProfile first second)
    (hpair : ∀ source : PaletteFormalBoundary first colour,
      ∀ context : PaletteFormalBoundary first
          (oppositeReversedWord colour),
        reversedBoundaryPairing n source.sourceValue
          context.sourceValue =
        reversedBoundaryPairing n (source.targetValue second)
          (context.targetValue second))
    (source : PaletteFormalBoundary first colour) :
    formalSourceClosure first colour
        (formalSourceEval first colour
          (Finsupp.single source 1)) =
      formalTargetClosure first second colour hprofile
        (formalTargetEval first second colour hprofile
          (Finsupp.single source 1)) := by
  apply Finsupp.lhom_ext'
  intro context
  apply LinearMap.ext_ring
  simpa [formalSourceClosure, formalTargetClosure,
    formalSourceContextEval, formalTargetContextEval,
    closureAgainstFormalContexts, formalSourceEval_single,
    formalTargetEval_single] using hpair source context

/-- The concrete algebraic closure comparison, ready for a geometric
proof that paired actual contexts recover closed Holant values. -/
noncomputable def paletteVisibleEquivOfPairingEq
    (hprofile : SamePaletteArityProfile first second)
    (hpair : ∀ source : PaletteFormalBoundary first colour,
      ∀ context : PaletteFormalBoundary first
          (oppositeReversedWord colour),
        reversedBoundaryPairing n source.sourceValue
          context.sourceValue =
        reversedBoundaryPairing n (source.targetValue second)
          (context.targetValue second)) :
    evaluatedVisible (formalSourceClosure first colour) ≃ₗ[F]
      evaluatedVisible (formalTargetClosure first second colour hprofile) :=
  paletteFormalVisibleEquiv first second colour hprofile
    (formalSourceClosure first colour)
    (formalTargetClosure first second colour hprofile)
    (formalClosures_mark_eq_of_pairing_eq first second colour
      hprofile hpair)

/-- The pairing-based equivalence still carries the individual actual
labelled diagram marks, not only the vector spaces they generate. -/
@[simp] theorem paletteVisibleEquivOfPairingEq_mark
    (hprofile : SamePaletteArityProfile first second)
    (hpair : ∀ source : PaletteFormalBoundary first colour,
      ∀ context : PaletteFormalBoundary first
          (oppositeReversedWord colour),
        reversedBoundaryPairing n source.sourceValue
          context.sourceValue =
        reversedBoundaryPairing n (source.targetValue second)
          (context.targetValue second))
    (source : PaletteFormalBoundary first colour) :
    paletteVisibleEquivOfPairingEq first second colour hprofile hpair
        (Submodule.Quotient.mk
          (formalSourceEval first colour
            (Finsupp.single source 1))) =
      Submodule.Quotient.mk
        (formalTargetEval first second colour hprofile
          (Finsupp.single source 1)) :=
  paletteFormalVisibleEquiv_mark first second colour hprofile
    (formalSourceClosure first colour)
    (formalTargetClosure first second colour hprofile)
    (formalClosures_mark_eq_of_pairing_eq first second colour
      hprofile hpair) source

/-- A boundary value is invisible exactly when it contracts to zero
with every actual legal opposite-colour context. Testing the marked
generators suffices because their span is the formal context space. -/
theorem formalSourceClosure_ker_iff_actual
    (palette : Palette F d) (colour : Fin n → Bool)
    (x : paletteBoundarySpan palette colour) :
    x ∈ (formalSourceClosure palette colour).ker ↔
      ∀ context,
        context ∈ actualBoundaryValues palette n
          (oppositeReversedWord colour) →
        reversedBoundaryPairing n x.val context = 0 := by
  constructor
  · intro hx context hcontext
    obtain ⟨diagram, rfl⟩ :=
      (PaletteFormalBoundary.range_sourceValue
        (first := palette)
        (colour := oppositeReversedWord colour)).symm ▸ hcontext
    have hzero := LinearMap.mem_ker.mp hx
    have hmark := congrArg
      (fun close => close (Finsupp.single diagram 1)) hzero
    simpa [formalSourceClosure, formalSourceContextEval,
      closureAgainstFormalContexts] using hmark
  · intro hcontext
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro context
    have hspan : Submodule.span F
        (actualBoundaryValues palette n
          (oppositeReversedWord colour)) ≤
        (reversedBoundaryPairingRight n x.val).ker := by
      apply Submodule.span_le.mpr
      intro value hvalue
      exact LinearMap.mem_ker.mpr (hcontext value hvalue)
    have hy : formalSourceContextEval palette colour context ∈
        Submodule.span F
          (actualBoundaryValues palette n
            (oppositeReversedWord colour)) := by
      exact (formalSourceEval palette
        (oppositeReversedWord colour) context).property
    have hzero := LinearMap.mem_ker.mp (hspan hy)
    change reversedBoundaryPairing n x.val
      (formalSourceContextEval palette colour context) = 0 at hzero
    simpa [formalSourceClosure, closureAgainstFormalContexts] using hzero

/-- The actual-context test is equivalent to testing every vector
in their span, by linearity in the context argument. -/
theorem formalSourceClosure_ker_iff_contextSpan
    (palette : Palette F d) (colour : Fin n → Bool)
    (x : paletteBoundarySpan palette colour) :
    x ∈ (formalSourceClosure palette colour).ker ↔
      ∀ context : paletteBoundarySpan palette
          (oppositeReversedWord colour),
        reversedBoundaryPairing n x.val context.val = 0 := by
  rw [formalSourceClosure_ker_iff_actual]
  constructor
  · intro h context
    have hspan : Submodule.span F
        (actualBoundaryValues palette n
          (oppositeReversedWord colour)) ≤
        (reversedBoundaryPairingRight n x.val).ker := by
      apply Submodule.span_le.mpr
      intro value hvalue
      exact LinearMap.mem_ker.mpr (h value hvalue)
    have hzero := LinearMap.mem_ker.mp (hspan context.property)
    exact hzero
  · intro h context hcontext
    exact h ⟨context, Submodule.subset_span hcontext⟩

end SymPlGH.Bridge
