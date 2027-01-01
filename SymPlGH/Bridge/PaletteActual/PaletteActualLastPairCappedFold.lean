module

public import SymPlGH.Bridge.PaletteActual.PaletteActualLastPairWriter
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCappedFold
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCapBound
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# Capped iteration of physical last-pair identification

One complete actual operator is the evolving state. A unit marker
requests one further width decrease. The total client uses an actual
identity of width two on malformed states of width zero or one. On
states of width at least two it calls the exact source-paid last-pair
writer. The generic capped threaded-list host provides an unconditional
polynomial-time machine; its exactness requires a bound on every true
prefix code.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

/-- Retain the source code when it has two wires; otherwise supply a
fixed actual identity of width two to make the next operation total. -/
noncomputable def actualPaletteLastPairSafeProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualPaletteAnyWidthOperator palette)
      (ActualPaletteAnyWidthOperator palette)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let width : Program _ _ A unaryNatBitEncoding :=
    (anyWidthOperatorWidthProgram signatureEncoding).comp
      (Program.eraseSubtype
        (anyWidthOperatorBitEncoding signatureEncoding) _)
  let one : Program _ _ A natBitEncoding :=
    constant A natBitEncoding 1
  let enough : Program _ _ A boolBitEncoding :=
    lessThan.comp (one.fanout (unaryToBinary.comp width))
  let identityTwo : Program _ _ A A :=
    constant A A
      ((actualPaletteAnyWidthIdentityProgramRawBacked palette
        signatureEncoding).run 2)
  exact (selectByBool A).comp
    (enough.fanout ((Program.identity A).fanout identityTwo))

/-- The safe last-pair program returns an operator of width more than one unchanged and replaces
    any other by the identity of width two. -/
@[simp] theorem actualPaletteLastPairSafeProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : ActualPaletteAnyWidthOperator palette) :
    (actualPaletteLastPairSafeProgram palette signatureEncoding).run
      input =
      if 1 < input.val.1 then input else
        (actualPaletteAnyWidthIdentityProgramRawBacked palette
          signatureEncoding).run 2 := by
  change (selectByBool
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding)).run
      ((lessThan.run
        (1, unaryToBinary.run
          ((anyWidthOperatorWidthProgram signatureEncoding).run
            input.val))),
        (input,
          (actualPaletteAnyWidthIdentityProgramRawBacked palette
            signatureEncoding).run 2)) = _
  simp only [selectByBool_run, unaryToBinary_run, lessThan_run]
  have hwidth :
      (anyWidthOperatorWidthProgram signatureEncoding).run
        input.val = input.val.1 := rfl
  rw [hwidth]
  simp only [decide_eq_true_eq]

/-- A complete actual code of width at least two is converted into
the checked `(remaining width, code)` input for one last-pair writer.
The fallback for width zero or one is the actual identity at width
two, so the program is total on every complete actual code. -/
noncomputable def actualPaletteLastPairClampedInputProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualPaletteAnyWidthOperator palette)
      (ActualPaletteLastPairInput palette)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding)
      (actualPaletteLastPairInputBitEncoding palette
        signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let U := unaryNatBitEncoding
  let safe := actualPaletteLastPairSafeProgram palette
    signatureEncoding
  let width : Program _ _ A U :=
    (anyWidthOperatorWidthProgram signatureEncoding).comp
      (Program.eraseSubtype
        (anyWidthOperatorBitEncoding signatureEncoding) _)
  let remaining : Program _ _ A U :=
    predecessorUnary.comp (predecessorUnary.comp (width.comp safe))
  let raw := remaining.fanout safe
  have hsafe (input : ActualPaletteAnyWidthOperator palette) :
      2 ≤ (safe.run input).val.1 := by
    rw [actualPaletteLastPairSafeProgram_run]
    by_cases h : 1 < input.val.1
    · simp [h]
      omega
    · simp [h]
  exact raw.certifyOutput (by
    intro input
    have hs := hsafe input
    change (safe.run input).val.1 =
      (((safe.run input).val.1 - 1) - 1) + 2
    omega)

/-- The clamped input program clamps the input of the last-pair step. -/
@[simp] theorem actualPaletteLastPairClampedInputProgram_run_val
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : ActualPaletteAnyWidthOperator palette) :
    ((actualPaletteLastPairClampedInputProgram palette
      signatureEncoding).run input).val =
      (((actualPaletteLastPairSafeProgram palette
        signatureEncoding).run input).val.1 - 1 - 1,
        (actualPaletteLastPairSafeProgram palette
          signatureEncoding).run input) := by
  rfl

/-- On every valid width, the checked input uses the original complete
source code and the exact remaining width. -/
theorem actualPaletteLastPairClampedInputProgram_run_valid
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : ActualPaletteLastPairInput palette) :
    (actualPaletteLastPairClampedInputProgram palette
      signatureEncoding).run input.val.2 = input := by
  apply Subtype.ext
  rw [actualPaletteLastPairClampedInputProgram_run_val,
    actualPaletteLastPairSafeProgram_run]
  rcases input with ⟨⟨left, operator⟩, hwidth⟩
  change operator.val.1 = left + 2 at hwidth
  simp only [hwidth, show 1 < left + 2 by omega, ↓reduceIte]
  congr 1

/-- One total physical shrinking step. A marker is a request for one
step; its byte is read by the fold but has no semantic data. -/
noncomputable def actualPaletteLastPairStepProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : ActualPaletteFixedWidthOperator palette 2)
    (inverseCurl : ActualPaletteFixedWidthOperator palette 1) :
    Program (ActualPaletteAnyWidthOperator palette × Unit)
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding) unitBitEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) :=
  (actualPaletteLastPairWriter palette signatureEncoding crossing
    inverseCurl).comp
      ((actualPaletteLastPairClampedInputProgram palette
        signatureEncoding).comp
          (projectFirst
            (actualPaletteAnyWidthOperatorBitEncoding palette
              signatureEncoding) unitBitEncoding))

/-- The last pair step program computes one step of the last pair fold. -/
theorem actualPaletteLastPairStepProgram_run_valid
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : ActualPaletteFixedWidthOperator palette 2)
    (inverseCurl : ActualPaletteFixedWidthOperator palette 1)
    (input : ActualPaletteLastPairInput palette) :
    (actualPaletteLastPairStepProgram palette signatureEncoding
      crossing inverseCurl).run (input.val.2, ()) =
      (actualPaletteLastPairWriter palette signatureEncoding
        crossing inverseCurl).run input := by
  change (actualPaletteLastPairWriter palette signatureEncoding
      crossing inverseCurl).run
        ((actualPaletteLastPairClampedInputProgram palette
          signatureEncoding).run input.val.2) = _
  rw [actualPaletteLastPairClampedInputProgram_run_valid]

/-- The physical structural size of one valid shrinking step grows
only linearly in its current width and the two fixed local codes. -/
theorem actualPaletteLastPairStepProgram_itemCount_le
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : ActualPaletteFixedWidthOperator palette 2)
    (inverseCurl : ActualPaletteFixedWidthOperator palette 1)
    (left : ℕ)
    (initial : ActualPaletteFixedWidthOperator palette (left + 2)) :
    ∃ next : ActualPaletteFixedWidthOperator palette (left + 1),
      (actualPaletteLastPairStepProgram palette signatureEncoding
        crossing inverseCurl).run (initial.asAnyWidth, ()) =
          next.asAnyWidth ∧
      next.val.itemCount ≤
        initial.val.itemCount + 8 * (left + 2) +
          crossing.val.itemCount + inverseCurl.val.itemCount := by
  let input : ActualPaletteLastPairInput palette :=
    ⟨(left, initial.asAnyWidth), rfl⟩
  obtain ⟨curl, hcurl, hrun⟩ :=
    actualPaletteLastPairWriter_run palette signatureEncoding
      crossing inverseCurl input
  let wide := actualAdjacentLastCode palette signatureEncoding left
    crossing.val crossing.property
  let next := actualIdentifyLastCode palette signatureEncoding left
    crossing.val crossing.property initial curl
  refine ⟨next,
    (actualPaletteLastPairStepProgram_run_valid palette
      signatureEncoding crossing inverseCurl input).trans hrun,
    ?_⟩
  have hwide : wide.val.itemCount ≤
      4 * (left + 2) + crossing.val.itemCount := by
    have h := actualAdjacentCanonicalCode_itemCount_le palette
      signatureEncoding (left + 1) crossing.val.itemCount
      (Fin.last left) crossing.val crossing.property (le_refl _)
    change (actualAdjacentCanonicalCode palette signatureEncoding
      (left + 1) (Fin.last left) crossing.val
        crossing.property).val.itemCount ≤ _
    simpa only [show (left + 1) + 1 = left + 2 by omega] using h
  have hcurlCount : curl.val.itemCount =
      4 * left + inverseCurl.val.itemCount := by
    have h := congrArg
      (fun operator : ActualPaletteAnyWidthOperator palette =>
        operator.val.2.itemCount) hcurl
    rw [actualFixedInverseCurlWriter_run_val] at h
    change ((OrderedGadget.identity F d left).horizontalJuxtapose
      inverseCurl.val).itemCount = curl.val.itemCount at h
    rw [OrderedGadget.itemCount_horizontalJuxtapose,
      OrderedGadget.identity_itemCount] at h
    exact h.symm
  have hfirst := OrderedGadget.itemCount_verticalCompose_add_three_mul_le
    initial.val wide.val
  have htrace := OrderedGadget.itemCount_partialTraceLast_add_three_le
    (initial.val.verticalCompose wide.val)
  have hlast := OrderedGadget.itemCount_verticalCompose_add_three_mul_le
    (initial.val.verticalCompose wide.val).partialTraceLast curl.val
  change ((initial.val.verticalCompose wide.val).partialTraceLast
    |>.verticalCompose curl.val).itemCount ≤ _
  omega

end SymPlGH.Bridge
