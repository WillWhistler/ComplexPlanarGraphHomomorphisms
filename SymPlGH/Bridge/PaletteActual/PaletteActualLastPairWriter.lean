module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPositivePartialTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalIdentifyLastCode
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedInverseCurlWriter
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPResources
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordStepMachine

/-!
# Uniform source-paid last-pair identification

The source includes a unary remaining width and a complete actual
operator at width two larger. The direct crossing and inverse curl are
fixed local compiler resources. Standard TM2 composition, trace, and
correction produce a complete actual code at the smaller width. This
is the variable-width physical step needed by a finite identification
schedule; the schedule loop and its global cap are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem

variable {F : Type} [Field F] {d : ℕ}

/-- Inputs of the last-pair writer: a count and an operator of sufficient width. -/
def ActualPaletteLastPairInput (palette : Palette F d) :=
  {source : ℕ × ActualPaletteAnyWidthOperator palette //
    source.2.val.1 = source.1 + 2}

/-- The bit encoding of `ActualPaletteLastPairInput palette`. -/
noncomputable def actualPaletteLastPairInputBitEncoding
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (ActualPaletteLastPairInput palette) :=
  BitEncoding.restrict
    (prodBitEncoding unaryNatBitEncoding
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding)) _

private theorem retype_asAnyWidth
    {palette : Palette F d}
    (source : ActualPaletteAnyWidthOperator palette)
    {width : ℕ} (h : source.val.1 = width) :
    (source.retype h).asAnyWidth = source := by
  rcases source with ⟨⟨actualWidth, gadget⟩, hactual⟩
  cases h
  rfl

/-- The uniform generator at the final adjacent slot is exactly the
fixed-width code used in the scalar-correct identification theorem. -/
theorem actualAdjacentLastCode_program
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (crossing : ActualPaletteFixedWidthOperator palette 2) :
    (actualPaletteAdjacentGeneratorProgramRawBacked palette
      signatureEncoding).run
        ((left, 0), crossing.asAnyWidth) =
      (actualAdjacentLastCode palette signatureEncoding left
        crossing.val crossing.property).asAnyWidth := by
  unfold actualAdjacentLastCode actualAdjacentCanonicalCode
  simp only [Fin.val_last, Nat.sub_self]
  exact (retype_asAnyWidth _ _).symm

theorem lastPair_firstPositive
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : ActualPaletteFixedWidthOperator palette 2)
    (input : ActualPaletteLastPairInput palette) :
    0 < ((actualPaletteAnyWidthWordStepProgram palette
      signatureEncoding).run
        (input.val.2,
          (actualAdjacentLastCode palette signatureEncoding
            input.val.1 crossing.val crossing.property).asAnyWidth)).val.1 := by
  let left := input.val.1
  let diagonal := input.val.2.retype input.property
  have hdiagonal : input.val.2 = diagonal.asAnyWidth :=
    (retype_asAnyWidth input.val.2 input.property).symm
  let wide := actualAdjacentLastCode palette signatureEncoding left
    crossing.val crossing.property
  have hstep := actualPaletteAnyWidthWordStepProgram_run_sameWidth
    palette signatureEncoding (left + 2) diagonal.val wide.val
      diagonal.property wide.property
  have hfst : ((actualPaletteAnyWidthWordStepProgram palette
      signatureEncoding).run
        (diagonal.asAnyWidth, wide.asAnyWidth)).val.1 =
        left + 2 := congrArg Sigma.fst hstep
  change 0 < ((actualPaletteAnyWidthWordStepProgram palette
      signatureEncoding).run (input.val.2, wide.asAnyWidth)).val.1
  rw [hdiagonal]
  exact hfst.symm ▸ (by omega : 0 < left + 2)

/-- Place the supplied crossing at the final adjacent slot. -/
noncomputable def actualPaletteLastPairWideProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : ActualPaletteFixedWidthOperator palette 2) :
    Program (ActualPaletteLastPairInput palette)
      (ActualPaletteAnyWidthOperator palette)
      (actualPaletteLastPairInputBitEncoding palette
        signatureEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let U := unaryNatBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let Input := actualPaletteLastPairInputBitEncoding palette
    signatureEncoding
  let raw : Program _ _ Input (prodBitEncoding U A) :=
    Program.eraseSubtype (prodBitEncoding U A) _
  let left := (projectFirst U A).comp raw
  let diagonal := (projectSecond U A).comp raw
  let zero : Program _ _ Input U := constant Input U 0
  let fixedCrossing : Program _ _ Input A :=
    constant Input A crossing.asAnyWidth
  exact (actualPaletteAdjacentGeneratorProgramRawBacked
    palette signatureEncoding).comp
      ((left.fanout zero).fanout fixedCrossing)

/-- The wide last-pair program composes the operator with the last adjacent crossing. -/
@[simp] theorem actualPaletteLastPairWideProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : ActualPaletteFixedWidthOperator palette 2)
    (input : ActualPaletteLastPairInput palette) :
    (actualPaletteLastPairWideProgram palette signatureEncoding
      crossing).run input =
      (actualAdjacentLastCode palette signatureEncoding input.val.1
        crossing.val crossing.property).asAnyWidth := by
  change (actualPaletteAdjacentGeneratorProgramRawBacked palette
    signatureEncoding).run
      ((input.val.1, 0), crossing.asAnyWidth) = _
  exact actualAdjacentLastCode_program palette signatureEncoding
    input.val.1 crossing

/-- Compose the source code with the placed crossing. -/
noncomputable def actualPaletteLastPairFirstProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : ActualPaletteFixedWidthOperator palette 2) :
    Program (ActualPaletteLastPairInput palette)
      (ActualPaletteAnyWidthOperator palette)
      (actualPaletteLastPairInputBitEncoding palette
        signatureEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let U := unaryNatBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let Input := actualPaletteLastPairInputBitEncoding palette
    signatureEncoding
  let raw : Program _ _ Input (prodBitEncoding U A) :=
    Program.eraseSubtype (prodBitEncoding U A) _
  let diagonal := (projectSecond U A).comp raw
  exact (actualPaletteAnyWidthWordStepProgram palette
    signatureEncoding).comp
      (diagonal.fanout
        (actualPaletteLastPairWideProgram palette signatureEncoding
          crossing))

/-- The first last-pair program composes the operator with the first crossing. -/
@[simp] theorem actualPaletteLastPairFirstProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : ActualPaletteFixedWidthOperator palette 2)
    (input : ActualPaletteLastPairInput palette) :
    (actualPaletteLastPairFirstProgram palette signatureEncoding
      crossing).run input =
      (actualPaletteAnyWidthWordStepProgram palette
        signatureEncoding).run
          (input.val.2,
            (actualAdjacentLastCode palette signatureEncoding
              input.val.1 crossing.val crossing.property).asAnyWidth) := by
  change (actualPaletteAnyWidthWordStepProgram palette
    signatureEncoding).run
      (input.val.2,
        (actualPaletteLastPairWideProgram palette signatureEncoding
          crossing).run input) = _
  rw [actualPaletteLastPairWideProgram_run]

/-- Certify the positive width needed by the trace machine. -/
noncomputable def actualPaletteLastPairPositiveProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : ActualPaletteFixedWidthOperator palette 2) :
    Program (ActualPaletteLastPairInput palette)
      {operator : ActualPaletteAnyWidthOperator palette //
        0 < operator.val.1}
      (actualPaletteLastPairInputBitEncoding palette
        signatureEncoding)
      (BitEncoding.restrict
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding) _) :=
  (actualPaletteLastPairFirstProgram palette signatureEncoding
    crossing).certifyOutput
    (predicate := fun operator : ActualPaletteAnyWidthOperator palette =>
      0 < operator.val.1)
    (by
      intro input
      rw [actualPaletteLastPairFirstProgram_run]
      exact lastPair_firstPositive palette signatureEncoding crossing input)

/-- Repack the positive code and trace its final wire. -/
noncomputable def actualPaletteLastPairTracedProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : ActualPaletteFixedWidthOperator palette 2) :
    Program (ActualPaletteLastPairInput palette)
      (ActualPaletteAnyWidthOperator palette)
      (actualPaletteLastPairInputBitEncoding palette
        signatureEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) :=
  (actualPalettePositivePartialTraceProgram palette
    signatureEncoding).comp
      ((actualPalettePositiveRepackProgram palette
        signatureEncoding).comp
          (actualPaletteLastPairPositiveProgram palette
            signatureEncoding crossing))

/-- Pad the fixed one-wire inverse curl to the current width. -/
noncomputable def actualPaletteLastPairCurlProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (inverseCurl : ActualPaletteFixedWidthOperator palette 1) :
    Program (ActualPaletteLastPairInput palette)
      (ActualPaletteAnyWidthOperator palette)
      (actualPaletteLastPairInputBitEncoding palette
        signatureEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let U := unaryNatBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let Input := actualPaletteLastPairInputBitEncoding palette
    signatureEncoding
  let raw : Program _ _ Input (prodBitEncoding U A) :=
    Program.eraseSubtype (prodBitEncoding U A) _
  let left := (projectFirst U A).comp raw
  exact (actualFixedInverseCurlWriter palette
    signatureEncoding inverseCurl).comp left

/-- The curl last-pair program composes the operator with the inverse curl. -/
@[simp] theorem actualPaletteLastPairCurlProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (inverseCurl : ActualPaletteFixedWidthOperator palette 1)
    (input : ActualPaletteLastPairInput palette) :
    (actualPaletteLastPairCurlProgram palette signatureEncoding
      inverseCurl).run input =
      (actualFixedInverseCurlWriter palette signatureEncoding
        inverseCurl).run input.val.1 := by
  rfl

/-- The uniform complete physical last-pair writer is polynomial in
the source-paid actual code and unary width. -/
noncomputable def actualPaletteLastPairWriter
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : ActualPaletteFixedWidthOperator palette 2)
    (inverseCurl : ActualPaletteFixedWidthOperator palette 1) :
    Program (ActualPaletteLastPairInput palette)
      (ActualPaletteAnyWidthOperator palette)
      (actualPaletteLastPairInputBitEncoding palette
        signatureEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) :=
  (actualPaletteAnyWidthWordStepProgram palette
    signatureEncoding).comp
      ((actualPaletteLastPairTracedProgram palette signatureEncoding
        crossing).fanout
        (actualPaletteLastPairCurlProgram palette signatureEncoding
          inverseCurl))

/-- The uniform writer prints the exact physical last-pair code at
every supplied width, including the inverse-curl correction. -/
theorem actualPaletteLastPairWriter_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : ActualPaletteFixedWidthOperator palette 2)
    (inverseCurl : ActualPaletteFixedWidthOperator palette 1)
    (input : ActualPaletteLastPairInput palette) :
    ∃ curl : ActualPaletteFixedWidthOperator palette
        (input.val.1 + 1),
      (actualFixedInverseCurlWriter palette signatureEncoding
        inverseCurl).run input.val.1 = curl.asAnyWidth ∧
      (actualPaletteLastPairWriter palette signatureEncoding
        crossing inverseCurl).run input =
        (actualIdentifyLastCode palette signatureEncoding
          input.val.1 crossing.val crossing.property
          (input.val.2.retype input.property) curl).asAnyWidth := by
  let left := input.val.1
  let diagonal := input.val.2.retype input.property
  have hdiagonal : input.val.2 = diagonal.asAnyWidth :=
    (retype_asAnyWidth input.val.2 input.property).symm
  let curlRaw := (actualFixedInverseCurlWriter palette
    signatureEncoding inverseCurl).run left
  have hcurlWidth : curlRaw.val.1 = left + 1 := by
    rw [actualFixedInverseCurlWriter_run_val]
    rfl
  let curl := curlRaw.retype hcurlWidth
  have hcurl : curlRaw = curl.asAnyWidth := by
    apply Subtype.ext
    cases hcurlWidth
    rfl
  refine ⟨curl, hcurl, ?_⟩
  let wide := actualAdjacentLastCode palette signatureEncoding left
    crossing.val crossing.property
  let first := (actualPaletteLastPairFirstProgram palette
    signatureEncoding crossing).run input
  have hfirst : first.val =
      (⟨left + 2, diagonal.val.verticalCompose wide.val⟩ :
        AnyWidthOperator F d) := by
    change ((actualPaletteLastPairFirstProgram palette
      signatureEncoding crossing).run input).val = _
    rw [actualPaletteLastPairFirstProgram_run, hdiagonal]
    exact actualPaletteAnyWidthWordStepProgram_run_sameWidth
      palette signatureEncoding (left + 2) diagonal.val wide.val
      diagonal.property wide.property
  have hposFirst : 0 < first.val.1 := by
    change 0 < ((actualPaletteLastPairFirstProgram palette
      signatureEncoding crossing).run input).val.1
    rw [actualPaletteLastPairFirstProgram_run]
    exact lastPair_firstPositive palette signatureEncoding
      crossing input
  have hpositive :
      (actualPaletteLastPairPositiveProgram palette
        signatureEncoding crossing).run input =
        ⟨first, hposFirst⟩ := by
    apply Subtype.ext
    change (actualPaletteLastPairFirstProgram palette
      signatureEncoding crossing).run input = first
    rfl
  let traced := (actualPaletteLastPairTracedProgram palette
    signatureEncoding crossing).run input
  have htraced : traced.val =
      (⟨left + 1,
          (diagonal.val.verticalCompose wide.val).partialTraceLast⟩ :
        AnyWidthOperator F d) := by
    have hallowed : diagonal.val.verticalCompose wide.val ∈
        (paletteRectangularGadgetClass palette).allowed
          (left + 2) (left + 2) := by
      have h := first.property
      rw [hfirst] at h
      exact h
    let canonical : ActualPalettePositiveOperator palette :=
      ⟨⟨⟨left + 2, diagonal.val.verticalCompose wide.val⟩,
          by
            change 0 < left + 2
            omega⟩, hallowed⟩
    have hcanonical :
        actualPalettePositiveRepack
          ((actualPaletteLastPairPositiveProgram palette
            signatureEncoding crossing).run input) = canonical := by
      rw [hpositive]
      apply Subtype.ext
      apply Subtype.ext
      exact hfirst
    change ((actualPalettePositivePartialTraceProgram palette
      signatureEncoding).run
        (actualPalettePositiveRepack
          ((actualPaletteLastPairPositiveProgram palette
            signatureEncoding crossing).run input))).val = _
    rw [hcanonical]
    rfl
  let tracedFixed : ActualPaletteFixedWidthOperator palette
      (left + 1) :=
    ⟨(diagonal.val.verticalCompose wide.val).partialTraceLast, by
      have h := traced.property
      rw [htraced] at h
      exact h⟩
  have htracedCode : traced = tracedFixed.asAnyWidth := by
    apply Subtype.ext
    exact htraced
  have houtput := actualPaletteAnyWidthWordStepProgram_run_sameWidth
    palette signatureEncoding (left + 1) tracedFixed.val curl.val
      tracedFixed.property curl.property
  apply Subtype.ext
  change ((actualPaletteAnyWidthWordStepProgram palette
      signatureEncoding).run
        (traced, curlRaw)).val = _
  rw [htracedCode, hcurl]
  have hcode : (actualIdentifyLastCode palette signatureEncoding left
      crossing.val crossing.property diagonal curl).val =
        tracedFixed.val.verticalCompose curl.val := by
    rfl
  exact houtput.trans (by
    change (⟨left + 1, tracedFixed.val.verticalCompose curl.val⟩ :
      AnyWidthOperator F d) =
      (⟨left + 1, (actualIdentifyLastCode palette signatureEncoding
        left crossing.val crossing.property diagonal curl).val⟩ :
          AnyWidthOperator F d)
    exact congrArg (fun gadget : OrderedGadget F d
      ((left + 1) + (left + 1)) =>
        (⟨left + 1, gadget⟩ : AnyWidthOperator F d)) hcode.symm)

/-- The costed variable-width writer performs exact diagonal
identification with the scalar of the fixed one-wire inverse curl. -/
theorem FixedActualCSPRoutingResources.lastPairWriter_matrix
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : ActualPaletteLastPairInput palette)
    (table : (Fin (input.val.1 + 2) → Domain d) → F)
    (hdiagonal :
      (input.val.2.retype input.property).val.operatorMatrix =
        Matrix.diagonal table) :
    ∃ final : ActualPaletteFixedWidthOperator palette
        (input.val.1 + 1),
      (actualPaletteLastPairWriter palette signatureEncoding
        R.crossing R.inverseCurl).run input = final.asAnyWidth ∧
      final.val.operatorMatrix = (R.inverseCurlScalar : F) •
        Matrix.diagonal
          (diagonalIdentifyLastTable input.val.1 table) := by
  obtain ⟨curl, hcurl, hrun⟩ :=
    actualPaletteLastPairWriter_run palette signatureEncoding
      R.crossing R.inverseCurl input
  obtain ⟨curlSpec, hcurlSpec, hcurlMatrix⟩ :=
    R.inverseCurl_atWidth signatureEncoding input.val.1
  have hcurlEq : curl = curlSpec := by
    apply Subtype.ext
    have h : curl.asAnyWidth = curlSpec.asAnyWidth :=
      hcurl.symm.trans hcurlSpec
    exact eq_of_heq (Sigma.mk.inj_iff.mp
      (congrArg Subtype.val h)).2
  let final := actualIdentifyLastCode palette signatureEncoding
    input.val.1 R.crossing.val R.crossing.property
    (input.val.2.retype input.property) curl
  refine ⟨final, hrun, ?_⟩
  exact actualIdentifyLastCode_matrix palette signatureEncoding
    input.val.1 R.weight R.weight_nonzero R.crossing.val
    R.crossing.property
    (by simpa only [rectangularOperatorMatrix_square] using
      R.crossing_matrix) table
    (input.val.2.retype input.property) hdiagonal curl
    (R.inverseCurlScalar : F) (hcurlEq ▸ hcurlMatrix)

end SymPlGH.Bridge
