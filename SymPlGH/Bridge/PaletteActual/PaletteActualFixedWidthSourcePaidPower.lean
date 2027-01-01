module

public import SymPlGH.Bridge.PaletteActual.PaletteActualGenericPrefixCapProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCappedMatrix
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid powers of a fixed actual palette operator

The input is a unary marker list. The machine prints a physical vertical
composition of one actual square operator per marker, starting from the
actual identity gadget. Its cap is computed from the input length and fixed
source resources. The result is an actual planar gadget with exactly the
claimed matrix power, including the empty word.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity SymPlGH.Complexity.Structured
variable {K : Type} [Field K] {d : ℕ}

/-- The identity operator of a width, the zeroth power. -/
def actualFixedPowerInitial (palette : Palette K d) (width : ℕ) :
    ActualPaletteFixedWidthOperator palette width :=
  ⟨OrderedGadget.identity K d width,
    (paletteRectangularGadgetClass palette).identity_mem width⟩

/-- The initial power operator has the identity matrix. -/
theorem actualFixedPowerInitial_matrix (palette : Palette K d) (width : ℕ) :
    (actualFixedPowerInitial palette width).val.operatorMatrix = 1 :=
  OrderedGadget.operatorMatrix_identity d width

/-- The initial fixed power boundary of width `width` has `4 * width` items. -/
theorem actualFixedPowerInitial_itemCount (palette : Palette K d) (width : ℕ) :
    (actualFixedPowerInitial palette width).val.itemCount = 4 * width :=
  OrderedGadget.identity_itemCount K d width

/-- The matrix of `m` copies of an operator is its `m`-th power. -/
theorem actualFixedPowerWord_matrix (palette : Palette K d) (width : ℕ)
    (entry : ActualPaletteFixedWidthOperator palette width) (m : ℕ) :
    actualPaletteWordMatrix (actualFixedPowerInitial palette width)
      (List.replicate m entry) = entry.val.operatorMatrix ^ m := by
  have hfold (count : ℕ)
      (initial : Matrix (Fin width → Fin d) (Fin width → Fin d) K) :
      (List.replicate count entry).foldl
          (fun matrix code => code.val.operatorMatrix * matrix) initial =
        entry.val.operatorMatrix ^ count * initial := by
    induction count generalizing initial with
    | zero => simp
    | succ count ih =>
        rw [List.replicate_succ, List.foldl_cons, ih, pow_succ]
        simp only [mul_assoc]
  rw [actualPaletteWordMatrix, hfold, actualFixedPowerInitial_matrix]
  simp

/-- The polynomial-time program sending `markers` to `List.replicate markers.length
    entry.asAnyWidth`. -/
noncomputable def actualFixedPowerWordProgram
    (palette : Palette K d)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K d arity))
    (width : ℕ) (entry : ActualPaletteFixedWidthOperator palette width) :
    Program (List Unit) (List (ActualPaletteAnyWidthOperator palette))
      (listBitEncoding unitBitEncoding)
      (listBitEncoding (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding)) :=
  mapFramedList (constant unitBitEncoding
    (actualPaletteAnyWidthOperatorBitEncoding palette signatureEncoding)
    entry.asAnyWidth)

/-- The power word program lists one copy of the operator per marker. -/
@[simp] theorem actualFixedPowerWordProgram_run
    (palette : Palette K d)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K d arity))
    (width : ℕ) (entry : ActualPaletteFixedWidthOperator palette width)
    (markers : List Unit) :
    (actualFixedPowerWordProgram palette signatureEncoding width entry).run markers =
      List.replicate markers.length entry.asAnyWidth := by
  change markers.map (fun _ : Unit => entry.asAnyWidth) = _
  simp only [List.map_const']

/-- The polynomial-time program sending `markers` to `actualPaletteWordPrefixCap palette
    signatureEncoding width (4 * width) entry.val.itemCount markers.length`. -/
noncomputable def actualFixedPowerCapProgram
    (palette : Palette K d)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K d arity))
    (width : ℕ) (entry : ActualPaletteFixedWidthOperator palette width) :
    Program (List Unit) ℕ
      (listBitEncoding unitBitEncoding) unaryNatBitEncoding := by
  let U := listBitEncoding unitBitEncoding
  let widthCode := constant U unaryNatBitEncoding width
  let initial := constant U unaryNatBitEncoding (4 * width)
  let generator := constant U unaryNatBitEncoding entry.val.itemCount
  let length := framedListLengthUnary unitBitEncoding
  exact (actualPaletteWordPrefixCapProgram palette signatureEncoding).comp
    (((widthCode.fanout initial).fanout generator).fanout length)

/-- The power cap program computes the prefix cap of the power word. -/
@[simp] theorem actualFixedPowerCapProgram_run
    (palette : Palette K d)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K d arity))
    (width : ℕ) (entry : ActualPaletteFixedWidthOperator palette width)
    (markers : List Unit) :
    (actualFixedPowerCapProgram palette signatureEncoding width entry).run markers =
      actualPaletteWordPrefixCap palette signatureEncoding width
        (4 * width) entry.val.itemCount markers.length := by
  simp [actualFixedPowerCapProgram, actualPaletteWordPrefixCapProgram_run]

/-- The source-paid program printing the powers of a fixed-width operator. -/
noncomputable def actualFixedPowerProgram
    (palette : Palette K d)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K d arity))
    (width : ℕ) (entry : ActualPaletteFixedWidthOperator palette width) :
    Program (List Unit) (ℕ × ActualPaletteAnyWidthOperator palette)
      (listBitEncoding unitBitEncoding)
      (prodBitEncoding unaryNatBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette signatureEncoding)) := by
  let U := listBitEncoding unitBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette signatureEncoding
  let initial := constant U A (actualFixedPowerInitial palette width).asAnyWidth
  let cap := actualFixedPowerCapProgram palette signatureEncoding width entry
  let word := actualFixedPowerWordProgram palette signatureEncoding width entry
  exact (actualPaletteAnyWidthWordCappedFoldProgram palette
    signatureEncoding).comp ((cap.fanout initial).fanout word)

/-- The fixed power program writes the iterated composition. -/
@[simp] theorem actualFixedPowerProgram_run
    (palette : Palette K d)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K d arity))
    (width : ℕ) (entry : ActualPaletteFixedWidthOperator palette width)
    (markers : List Unit) :
    (actualFixedPowerProgram palette signatureEncoding width entry).run markers =
      (actualPaletteAnyWidthWordCappedFoldProgram palette
        signatureEncoding).run
        ((actualPaletteWordPrefixCap palette signatureEncoding width
            (4 * width) entry.val.itemCount markers.length,
          (actualFixedPowerInitial palette width).asAnyWidth),
          List.replicate markers.length entry.asAnyWidth) := by
  change (actualPaletteAnyWidthWordCappedFoldProgram palette
      signatureEncoding).run
        (((actualFixedPowerCapProgram palette signatureEncoding width entry).run markers,
          (actualFixedPowerInitial palette width).asAnyWidth),
          (actualFixedPowerWordProgram palette signatureEncoding width entry).run markers) = _
  rw [actualFixedPowerCapProgram_run, actualFixedPowerWordProgram_run]

/-- The fixed power program writes the exact power boundary. -/
theorem actualFixedPowerProgram_exact
    (palette : Palette K d)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K d arity))
    (width : ℕ) (entry : ActualPaletteFixedWidthOperator palette width)
    (markers : List Unit) :
    ∃ result : ActualPaletteFixedWidthOperator palette width,
      (actualFixedPowerProgram palette signatureEncoding width entry).run markers =
        (actualPaletteWordPrefixCap palette signatureEncoding width
            (4 * width) entry.val.itemCount markers.length, result.asAnyWidth) ∧
      result.val.operatorMatrix =
        entry.val.operatorMatrix ^ markers.length := by
  have hentry : ∀ code ∈ List.replicate markers.length entry,
      code.val.itemCount ≤ entry.val.itemCount := by
    intro code hcode
    have hsame : code = entry := (List.mem_replicate.mp hcode).2
    subst code
    exact le_refl _
  obtain ⟨result, hrun, hmatrix⟩ :=
    actualPaletteAnyWidthWordCappedFoldProgram_matrix_of_budgets
      palette signatureEncoding width (4 * width) entry.val.itemCount
      (actualFixedPowerInitial palette width) (List.replicate markers.length entry)
      (by rw [actualFixedPowerInitial_itemCount]) hentry
  refine ⟨result, ?_, ?_⟩
  · rw [actualFixedPowerProgram_run]
    simpa only [List.length_replicate, List.map_replicate] using hrun
  · exact hmatrix.trans (actualFixedPowerWord_matrix palette width entry markers.length)

end SymPlGH.Bridge
