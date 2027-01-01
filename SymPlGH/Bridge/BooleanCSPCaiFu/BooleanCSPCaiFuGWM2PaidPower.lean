module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWM2DegreeFourGroupedOperator
public import SymPlGH.Bridge.PaletteActual.PaletteActualGenericPrefixCapProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceIdentityTrace
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid planar powers of the degree-three/four M₂ transfers

One unary marker per recursive step prints the complete actual grouped
width-two gadget.  A standard TM2 computes the structural prefix cap and
runs the checked physical vertical fold.  The resulting full
Boolean operator is exactly the power of the physical transfer matrix;
its row/column orientation is recorded by `guoWilliamsM2FullOperatorMatrix`.
The symmetric three-coordinate projection and starter construction are
separate from this full four-coordinate operator statement.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity SymPlGH.Complexity.Structured
variable {K : Type} [Field K]

/-- The width-two identity operator, the zeroth power. -/
def groupedPowerInitial (palette : Palette K 2) :
    ActualPaletteFixedWidthOperator palette 2 :=
  ⟨OrderedGadget.identity K 2 2,
    (paletteRectangularGadgetClass palette).identity_mem 2⟩

/-- The polynomial-time program sending `markers` to `List.replicate markers.length
    entry.asAnyWidth`. -/
noncomputable def groupedPowerWordProgram
    (palette : Palette K 2)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (entry : ActualPaletteFixedWidthOperator palette 2) :
    Program (List Unit) (List (ActualPaletteAnyWidthOperator palette))
      (listBitEncoding unitBitEncoding)
      (listBitEncoding (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding)) :=
  mapFramedList (constant unitBitEncoding
    (actualPaletteAnyWidthOperatorBitEncoding palette signatureEncoding)
    entry.asAnyWidth)

/-- The power word program lists one copy of the operator per marker. -/
@[simp] theorem groupedPowerWordProgram_run
    (palette : Palette K 2)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (entry : ActualPaletteFixedWidthOperator palette 2)
    (markers : List Unit) :
    (groupedPowerWordProgram palette signatureEncoding entry).run markers =
      List.replicate markers.length entry.asAnyWidth := by
  change markers.map (fun _ : Unit => entry.asAnyWidth) = _
  simp only [List.map_const']

/-- The polynomial-time program sending `markers` to `actualPaletteWordPrefixCap palette
    signatureEncoding 2 8 entry.val.itemCount markers.length`. -/
noncomputable def groupedPowerCapProgram
    (palette : Palette K 2)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (entry : ActualPaletteFixedWidthOperator palette 2) :
    Program (List Unit) ℕ
      (listBitEncoding unitBitEncoding) unaryNatBitEncoding := by
  let U := listBitEncoding unitBitEncoding
  let width := constant U unaryNatBitEncoding 2
  let initial := constant U unaryNatBitEncoding 8
  let generator := constant U unaryNatBitEncoding entry.val.itemCount
  let length := framedListLengthUnary unitBitEncoding
  exact (actualPaletteWordPrefixCapProgram palette signatureEncoding).comp
    (((width.fanout initial).fanout generator).fanout length)

/-- The cap program computes the prefix cap for the power word. -/
@[simp] theorem groupedPowerCapProgram_run
    (palette : Palette K 2)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (entry : ActualPaletteFixedWidthOperator palette 2)
    (markers : List Unit) :
    (groupedPowerCapProgram palette signatureEncoding entry).run markers =
      actualPaletteWordPrefixCap palette signatureEncoding 2 8
        entry.val.itemCount markers.length := by
  simp [groupedPowerCapProgram, actualPaletteWordPrefixCapProgram_run]

/-- The source-paid program printing the powers of a width-two operator. -/
noncomputable def groupedPowerProgram
    (palette : Palette K 2)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (entry : ActualPaletteFixedWidthOperator palette 2) :
    Program (List Unit) (ℕ × ActualPaletteAnyWidthOperator palette)
      (listBitEncoding unitBitEncoding)
      (prodBitEncoding unaryNatBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette signatureEncoding)) := by
  let U := listBitEncoding unitBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette signatureEncoding
  let initial := constant U A (groupedPowerInitial palette).asAnyWidth
  let cap := groupedPowerCapProgram palette signatureEncoding entry
  let word := groupedPowerWordProgram palette signatureEncoding entry
  exact (actualPaletteAnyWidthWordCappedFoldProgram palette
    signatureEncoding).comp ((cap.fanout initial).fanout word)

/-- The power program folds the power word with the prefix cap. -/
@[simp] theorem groupedPowerProgram_run
    (palette : Palette K 2)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (entry : ActualPaletteFixedWidthOperator palette 2)
    (markers : List Unit) :
    (groupedPowerProgram palette signatureEncoding entry).run markers =
      (actualPaletteAnyWidthWordCappedFoldProgram palette
        signatureEncoding).run
        ((actualPaletteWordPrefixCap palette signatureEncoding 2 8
            entry.val.itemCount markers.length,
          (groupedPowerInitial palette).asAnyWidth),
          List.replicate markers.length entry.asAnyWidth) := by
  change (actualPaletteAnyWidthWordCappedFoldProgram palette
      signatureEncoding).run
        (((groupedPowerCapProgram palette signatureEncoding entry).run markers,
          (groupedPowerInitial palette).asAnyWidth),
          (groupedPowerWordProgram palette signatureEncoding entry).run markers) = _
  rw [groupedPowerCapProgram_run, groupedPowerWordProgram_run]

end SymPlGH.Bridge
