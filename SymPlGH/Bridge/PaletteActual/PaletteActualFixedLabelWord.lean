module

public import SymPlGH.Bridge.Palette.PaletteOperatorTrace
public import SymPlGH.Bridge.ActualLabelledVerticalFoldMachine
public import SymPlGH.Bridge.ActualLabelledRawJuxtaposeMachine
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCappedMatrix

/-!
# Chosen palette labels through actual word composition and trace

Physical actual-operator codes contain vertex signature tables but
erase the chosen `(shore,index)` palette labels. A fixed-resource
compiler may attach chosen labels to its local resources and propagate
them by concatenation. These statements identify the exact label
stream for composition and complete trace; costed source printing of
the per-factor local streams is a separate step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d width : ℕ}
variable {palette : Palette F d}

private theorem castPortCount_labelWords
    {m n : ℕ} {gadget : OrderedGadget F d m}
    (cert : PaletteFlagGadget palette gadget) (hcount : m = n) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (cert.castPortCount hcount).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode := by
  cases hcount
  rfl

private theorem closePair_labelWords
    {n : ℕ} {gadget : OrderedGadget F d n}
    (cert : PaletteFlagGadget palette gadget)
    (first second : Fin n) (hdistinct : first ≠ second)
    (hopposite : cert.boundaryColour (gadget.codePort first) ≠
      cert.boundaryColour (gadget.codePort second)) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (cert.closePair first second hdistinct hopposite).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode := by
  rw [PaletteFlagGadget.closePair_labelledCode]
  rfl

private theorem relabel_labelWords
    {n : ℕ} {gadget : OrderedGadget F d n}
    (cert : PaletteFlagGadget palette gadget)
    (permutation : Equiv.Perm (Fin n)) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (cert.relabel permutation).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode := by
  rfl

private theorem rotateExternalN_labelWords
    {n : ℕ} {gadget : OrderedGadget F d n}
    (cert : PaletteFlagGadget palette gadget) (steps : ℕ) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (cert.rotateExternalN steps).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode := by
  induction steps generalizing gadget with
  | zero => rfl
  | succ steps ih =>
      change LabelledCode.encodedWords closedVertexLabelEncoding
          ((cert.relabel (finRotate n)).rotateExternalN
            steps).labelledCode = _
      rw [ih, relabel_labelWords]

/-- Horizontal placement concatenates the chosen vertex-label words;
boundary rotations change no labels. -/
theorem PaletteFlagGadget.horizontalJuxtapose_labelWords
    {a b : ℕ}
    {first : OrderedGadget F d (a + a)}
    {second : OrderedGadget F d (b + b)}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (firstCert.horizontalJuxtapose secondCert).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        firstCert.labelledCode ++
      LabelledCode.encodedWords closedVertexLabelEncoding
        secondCert.labelledCode := by
  let rotated := firstCert.rotateExternalN a
  let joined := rotated.juxtapose secondCert
  let outer := joined.rotateExternalN (a + b + b)
  have hcast := castPortCount_labelWords outer
    (by omega : (a + a) + (b + b) = (a + b) + (a + b))
  have houter := rotateExternalN_labelWords joined (a + b + b)
  have hfirst := rotateExternalN_labelWords firstCert a
  have hjoin := paletteLabelRawJuxtaposeProgram_actual_run
    rotated secondCert
  change LabelledCode.encodedWords closedVertexLabelEncoding
      (outer.castPortCount (by omega)).labelledCode = _
  calc
    _ = LabelledCode.encodedWords closedVertexLabelEncoding
        outer.labelledCode := hcast
    _ = LabelledCode.encodedWords closedVertexLabelEncoding
        joined.labelledCode := houter
    _ = LabelledCode.encodedWords closedVertexLabelEncoding
        rotated.labelledCode ++
        LabelledCode.encodedWords closedVertexLabelEncoding
          secondCert.labelledCode := (congrArg Prod.snd hjoin).symm
    _ = _ := by rw [hfirst]

/-- The chosen palette labels are unchanged by one standard last-pair
partial trace; only flags and boundary colours change. -/
theorem PaletteFlagGadget.partialTraceLast_labelWords
    {gadget : OrderedGadget F d
      ((width + 1) + (width + 1))}
    (cert : PaletteFlagGadget palette gadget)
    (hstandard : cert.IsStandard) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (cert.partialTraceLast hstandard).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode := by
  let first := OrderedGadget.traceLastColumnPort width
  let second := OrderedGadget.traceLastRowPort width
  have hopposite : cert.boundaryColour (gadget.codePort first) ≠
      cert.boundaryColour (gadget.codePort second) := by
    have hfirst := PaletteFlagGadget.isStandard_boundaryColour
      cert hstandard (gadget.codePort first)
    have hsecond := PaletteFlagGadget.isStandard_boundaryColour
      cert hstandard (gadget.codePort second)
    rw [PaletteFlagGadget.codePort_val] at hfirst hsecond
    have hlt : ¬ width + 1 ≤ first.val := by
      simp [first, OrderedGadget.traceLastColumnPort]
    have hle : width + 1 ≤ second.val := by
      simp [second, OrderedGadget.traceLastRowPort]
    simp [hlt] at hfirst
    simp [hle] at hsecond
    rw [hfirst, hsecond]
    decide
  let closed := cert.closePair first second
    (OrderedGadget.traceLastColumnPort_ne_rowPort width) hopposite
  have hcast := castPortCount_labelWords closed
    (by omega : ((width + 1) + (width + 1)) - 2 = width + width)
  have hclose := closePair_labelWords cert first second
    (OrderedGadget.traceLastColumnPort_ne_rowPort width) hopposite
  change LabelledCode.encodedWords closedVertexLabelEncoding
      (closed.castPortCount (by omega)).labelledCode = _
  exact hcast.trans hclose

/-- Complete trace keeps the exact chosen palette label stream. -/
theorem PaletteFlagGadget.traceAll_labelWords
    (width : ℕ)
    {gadget : OrderedGadget F d (width + width)}
    (cert : PaletteFlagGadget palette gadget)
    (hstandard : cert.IsStandard) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (cert.traceAll width hstandard).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode := by
  induction width with
  | zero => rfl
  | succ width ih =>
      change LabelledCode.encodedWords closedVertexLabelEncoding
          ((cert.partialTraceLast hstandard).traceAll width
            (PaletteFlagGadget.partialTraceLast_isStandard
              cert hstandard)).labelledCode = _
      rw [ih, PaletteFlagGadget.partialTraceLast_labelWords]

omit [Field F] in
private theorem verticalFold_eq_middleFold
    (width remaining : ℕ)
    (gadget : OrderedGadget F d
      (width + remaining + remaining + width)) :
    OrderedGadget.verticalFold width remaining gadget =
      OrderedGadget.middleFold width width remaining gadget := by
  induction remaining with
  | zero => rfl
  | succ remaining ih =>
      change OrderedGadget.verticalFold width remaining
          (OrderedGadget.verticalStep width remaining gadget) =
        OrderedGadget.middleFold width width remaining
          (OrderedGadget.middleStep width width remaining gadget)
      have hstep : OrderedGadget.verticalStep width remaining gadget =
          OrderedGadget.middleStep width width remaining gadget := rfl
      rw [hstep]
      exact ih _

omit [Field F] in
/-- The exact physical square-word step is the rectangular
composition used by chosen palette certificates. -/
theorem actualVerticalCompose_eq_rectangular
    (first second : OrderedGadget F d (width + width)) :
    first.verticalCompose second =
      first.rectangularVerticalCompose second := by
  unfold OrderedGadget.verticalCompose
    OrderedGadget.rectangularVerticalCompose
  exact verticalFold_eq_middleFold width width _

/-- Chosen palette certificate on one actual fixed-width operator.
The certificate is compile-time metadata when the operator is a fixed
resource; it is not encoded in the ordinary actual-operator word. -/
structure ChosenActualFixedWidthOperator
    (palette : Palette F d) (width : ℕ) where
  actual : ActualPaletteFixedWidthOperator palette width
  certificate : PaletteFlagGadget palette actual.val
  standard : certificate.IsStandard

namespace ChosenActualFixedWidthOperator

variable {palette : Palette F d} {width : ℕ}

/-- The encoded vertex label words of a chosen operator. -/
def labelWords (letter : ChosenActualFixedWidthOperator palette width) :
    List (List Bool) :=
  LabelledCode.encodedWords closedVertexLabelEncoding
    letter.certificate.labelledCode

/-- One physical chronological step propagates the chosen labels by
concatenating the existing and appended vertex rows. -/
def verticalCompose
    (first second : ChosenActualFixedWidthOperator palette width) :
    ChosenActualFixedWidthOperator palette width := by
  let result := first.actual.val.rectangularVerticalCompose second.actual.val
  have hallowed : result ∈
      (paletteRectangularGadgetClass palette).allowed width width := by
    exact (paletteRectangularGadgetClass palette).compose_mem
      first.actual.property second.actual.property
  exact {
    actual := ⟨result, hallowed⟩
    certificate := first.certificate.rectangularVerticalCompose
      second.certificate first.standard second.standard
    standard := PaletteFlagGadget.rectangularVerticalCompose_isStandard
      first.certificate second.certificate first.standard second.standard }

/-- The actual operator of a vertical composite is the vertical composite of the actual operators. -/
theorem verticalCompose_actual
    (first second : ChosenActualFixedWidthOperator palette width) :
    (first.verticalCompose second).actual.val =
      first.actual.val.verticalCompose second.actual.val := by
  change first.actual.val.rectangularVerticalCompose second.actual.val =
    first.actual.val.verticalCompose second.actual.val
  exact (actualVerticalCompose_eq_rectangular _ _).symm

/-- The label words of a vertical composition are those of the first operator followed by those of
    the second. -/
theorem verticalCompose_labelWords
    (first second : ChosenActualFixedWidthOperator palette width) :
    (first.verticalCompose second).labelWords =
      first.labelWords ++ second.labelWords := by
  change LabelledCode.encodedWords closedVertexLabelEncoding
      (first.certificate.rectangularVerticalCompose
        second.certificate first.standard second.standard).labelledCode = _
  have hfold := PaletteFlagGadget.rectangularVerticalCompose_labelWords
    first.certificate second.certificate first.standard second.standard
  have hjoin := paletteLabelRawJuxtaposeProgram_actual_run
    first.certificate second.certificate
  rw [hfold]
  exact (congrArg Prod.snd hjoin).symm

/-- Left-associated physical word, matching the standard TM2's
chronological step order. -/
def word (initial : ChosenActualFixedWidthOperator palette width) :
    List (ChosenActualFixedWidthOperator palette width) →
      ChosenActualFixedWidthOperator palette width
  | [] => initial
  | entry :: rest => word (initial.verticalCompose entry) rest

/-- The label words of a word of chosen operators are the concatenated label words of its entries. -/
theorem word_labelWords
    (initial : ChosenActualFixedWidthOperator palette width)
    (entries : List (ChosenActualFixedWidthOperator palette width)) :
    (word initial entries).labelWords =
      initial.labelWords ++ (entries.map labelWords).flatten := by
  induction entries generalizing initial with
  | nil => simp [word]
  | cons entry rest ih =>
      rw [word, ih, verticalCompose_labelWords]
      simp only [List.map_cons, List.flatten_cons]
      rw [List.append_assoc]

/-- The actual operator of a word of chosen operators is the word of their actual operators. -/
theorem word_actual
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (initial : ChosenActualFixedWidthOperator palette width)
    (entries : List (ChosenActualFixedWidthOperator palette width)) :
    (word initial entries).actual.asAnyWidth =
      stateAfter
        (actualPaletteAnyWidthWordStepProgram palette
          signatureEncoding).run initial.actual.asAnyWidth
        (entries.map fun entry => entry.actual.asAnyWidth) := by
  induction entries generalizing initial with
  | nil => rfl
  | cons entry rest ih =>
      rw [word, ih]
      simp only [List.map_cons]
      change _ = stateAfter
        (actualPaletteAnyWidthWordStepProgram palette
          signatureEncoding).run
          ((actualPaletteAnyWidthWordStepProgram palette
            signatureEncoding).run
              (initial.actual.asAnyWidth, entry.actual.asAnyWidth))
          (rest.map fun entry => entry.actual.asAnyWidth)
      congr 1
      have hstep := actualPaletteAnyWidthWordStepProgram_run_sameWidth
        palette signatureEncoding width initial.actual.val
        entry.actual.val initial.actual.property entry.actual.property
      apply Subtype.ext
      change (⟨width, (initial.verticalCompose entry).actual.val⟩ :
          AnyWidthOperator F d) =
        ((actualPaletteAnyWidthWordStepProgram palette
          signatureEncoding).run
            (initial.actual.asAnyWidth, entry.actual.asAnyWidth)).val
      rw [verticalCompose_actual]
      exact hstep.symm

end ChosenActualFixedWidthOperator

end SymPlGH.Bridge
