module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterCircleFree
public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryLabelProvenance
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedRouteLabelProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualSquareWordLabelProgram
public import SymPlGH.Bridge.ActualLabelledReindexMachine
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-! Exact chosen original-palette labels for the paid width-one starter. -/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity SymPlGH.Complexity.Structured
variable {K : Type} [Field K]

/-- The chosen transfer certificate, repeated in chronological physical order. -/
noncomputable def chosenWidthOnePowerBoundary
    (palette : Palette K 2)
    (chosen : ChosenActualFixedWidthOperator palette 1)
    (markers : List Unit) :
    PaletteFormalBoundary palette (PaletteFlagGadget.standardColour 1 1) := by
  let word := (chosenWidthOneIdentity palette).word
    (List.replicate markers.length chosen)
  exact ⟨word.actual.val, word.actual.property.1, word.certificate, word.standard⟩

/-- The power boundary of a width-one operator uses only allowed labels. -/
theorem chosenWidthOnePowerBoundary_usesLabels
    (palette : Palette K 2) (chosen : ChosenActualFixedWidthOperator palette 1)
    (markers : List Unit) {allowed : Bool × ℕ → Prop}
    (uses : PaletteCodeUsesLabels allowed chosen.certificate.labelledCode) :
    (chosenWidthOnePowerBoundary palette chosen markers).UsesLabels allowed := by
  let id := chosenWidthOneIdentity palette
  let letters := List.replicate markers.length chosen
  change PaletteCodeUsesLabels allowed (id.word letters).certificate.labelledCode
  refine (PaletteCodeUsesLabels.encodedWords_iff (allowed := allowed)
    (id.word letters).certificate.labelledCode).mpr ?_
  intro word appears
  change word ∈ (id.word letters).labelWords at appears
  rw [ChosenActualFixedWidthOperator.word_labelWords] at appears
  rcases List.mem_append.mp appears with fromId | fromLetter
  · obtain ⟨vertex, _⟩ := List.mem_ofFn.mp fromId
    exact Fin.elim0 vertex
  · obtain ⟨words, picked, occurs⟩ := List.mem_flatten.mp fromLetter
    obtain ⟨letter, member, rfl⟩ := List.mem_map.mp picked
    have same := (List.mem_replicate.mp member).2
    subst letter
    exact (PaletteCodeUsesLabels.encodedWords_iff _).mp uses word occurs

/-- The power boundary of a width-one operator has the gadget computed by the power program. -/
theorem chosenWidthOnePowerBoundary_gadget
    (palette : Palette K 2)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (chosen : ChosenActualFixedWidthOperator palette 1)
    (markers : List Unit) :
    (chosenWidthOnePowerBoundary palette chosen markers).gadget =
      ((actualFixedPowerWidthOneProgram palette signatureEncoding
        chosen.actual).run markers).gadget := by
  have hrun := actualFixedPowerProgram_chosenWord palette signatureEncoding
    chosen markers
  let input := (actualFixedPowerWidthOneProgram palette signatureEncoding
    chosen.actual).run markers
  have hsame :
      input.toFixed.asAnyWidth =
        ((chosenWidthOneIdentity palette).word
          (List.replicate markers.length chosen)).actual.asAnyWidth := by
    rw [ActualWidthOneMixedOperator.toFixed_asAnyWidth]
    exact congrArg Prod.snd hrun
  have hfixed : input.toFixed.val =
      ((chosenWidthOneIdentity palette).word
        (List.replicate markers.length chosen)).actual.val := by
    have hval := congrArg Subtype.val hsame
    exact eq_of_heq (Sigma.mk.inj_iff.mp hval).2
  have hinputGadget : input.gadget = input.toFixed.val := by
    rcases input with ⟨⟨⟨width, gadget⟩, hactual⟩, hwidth⟩
    cases hwidth
    rfl
  exact hfixed.symm.trans hinputGadget.symm

/-- The right starter boundary of a chosen width-one power. -/
noncomputable def chosenWidthOneRightStarterBoundary
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (chosen : ChosenActualFixedWidthOperator palette 1)
    (markers : List Unit) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  (((G.rotate.juxtapose
      (chosenWidthOnePowerBoundary palette chosen markers).rotate).closeAdjacentCanonical
      (1 : Fin 4) (2 : Fin 4) (0 : Fin 4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).rotate).relabelColour (by
        funext i
        fin_cases i <;> decide)

/-- The width-one right starter boundary uses only labels used by the start boundary and the chosen
    operator. -/
theorem chosenWidthOneRightStarterBoundary_usesLabels
    (palette : Palette K 2) (start : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (chosen : ChosenActualFixedWidthOperator palette 1) (markers : List Unit)
    {allowed : Bool × ℕ → Prop} (startUses : start.UsesLabels allowed)
    (chosenUses : PaletteCodeUsesLabels allowed chosen.certificate.labelledCode) :
    (chosenWidthOneRightStarterBoundary palette start chosen markers).UsesLabels allowed := by
  have powerUses := chosenWidthOnePowerBoundary_usesLabels palette chosen markers chosenUses
  have joined := PaletteFormalBoundary.usesLabels_juxtapose
    (PaletteFormalBoundary.usesLabels_rotate startUses) (PaletteFormalBoundary.usesLabels_rotate powerUses)
  unfold chosenWidthOneRightStarterBoundary
  refine PaletteFormalBoundary.usesLabels_relabelColour _ (PaletteFormalBoundary.usesLabels_rotate ?_)
  exact PaletteFormalBoundary.usesLabels_closeAdjacentCanonical joined _ _ _ _ _ _ _ _ _

private def starterGadgetShape
    (first second : OrderedGadget K 2 2) : OrderedGadget K 2 2 :=
  (((first.relabel (finRotate 2)).juxtapose
    (second.relabel (finRotate 2))).closePair (1 : Fin 4) (2 : Fin 4)
      (by decide)).relabel (finRotate 2)

private theorem relabelColour_gadget
    {palette : Palette K 2} {n : ℕ}
    {first second : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette first)
    (h : first = second) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

private theorem closeAdjacentCanonical_gadget
    {palette : Palette K 2} {word : Fin 4 → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (hcolour : word 1 ≠ word 2) :
    (diagram.closeAdjacentCanonical 1 2 0
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hcolour).gadget = diagram.gadget.closePair 1 2 (by decide) := by
  unfold PaletteFormalBoundary.closeAdjacentCanonical
  rw [relabelColour_gadget]
  rfl

/-- The gadget of the width-one right starter boundary is the gadget printed by the starter
    program. -/
theorem chosenWidthOneRightStarterBoundary_gadget
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (chosen : ChosenActualFixedWidthOperator palette 1)
    (markers : List Unit) :
    (chosenWidthOneRightStarterBoundary palette G chosen markers).gadget =
      ((actualWidthOneRightStarterPowerProgram palette G signatureEncoding
        chosen.actual).run markers).val := by
  let input := (actualFixedPowerWidthOneProgram palette signatureEncoding
    chosen.actual).run markers
  have hpower := chosenWidthOnePowerBoundary_gadget palette
    signatureEncoding chosen markers
  have hraw := actualWidthOneRightStarterCodeProgram_run_val palette G
    signatureEncoding input
  change (chosenWidthOneRightStarterBoundary palette G chosen markers).gadget =
    ((actualWidthOneRightStarterCodeProgram palette G signatureEncoding).run input).val
  rw [hraw]
  unfold chosenWidthOneRightStarterBoundary
    actualWidthOneRightStarterRawBoundary
  have hbody :
      (chosenWidthOnePowerBoundary palette chosen markers).gadget =
        input.boundary.gadget := by
    exact hpower.trans (ActualWidthOneMixedOperator.boundary_gadget palette input).symm
  rw [relabelColour_gadget, relabelColour_gadget]
  simp only [PaletteFormalBoundary.rotate]
  rw [closeAdjacentCanonical_gadget, closeAdjacentCanonical_gadget]
  change starterGadgetShape G.gadget
      (chosenWidthOnePowerBoundary palette chosen markers).gadget =
    starterGadgetShape G.gadget input.boundary.gadget
  exact congrArg (starterGadgetShape G.gadget) hbody

private theorem rotate_labelWords
    {palette : Palette K 2} {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) :
    LabelledCode.encodedWords closedVertexLabelEncoding
      diagram.rotate.cert.labelledCode =
    LabelledCode.encodedWords closedVertexLabelEncoding
      diagram.cert.labelledCode := by
  rfl

private theorem relabelColour_labelWords
    {palette : Palette K 2} {n : ℕ}
    {first second : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette first)
    (h : first = second) :
    LabelledCode.encodedWords closedVertexLabelEncoding
      (diagram.relabelColour h).cert.labelledCode =
    LabelledCode.encodedWords closedVertexLabelEncoding
      diagram.cert.labelledCode := by
  cases h
  rfl

private theorem closeAdjacentCanonical_labelWords
    {palette : Palette K 2} {word : Fin 4 → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (hcolour : word 1 ≠ word 2) :
    LabelledCode.encodedWords closedVertexLabelEncoding
      (diagram.closeAdjacentCanonical 1 2 0
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hcolour).cert.labelledCode =
    LabelledCode.encodedWords closedVertexLabelEncoding
      diagram.cert.labelledCode := by
  unfold PaletteFormalBoundary.closeAdjacentCanonical
  rw [relabelColour_labelWords]
  change LabelledCode.encodedWords closedVertexLabelEncoding
      (diagram.cert.closePair 1 2 (by decide)
        (diagram.boundaryColour_ne_of_word_ne 1 2 hcolour)).labelledCode = _
  rfl

/-- The label words of the power boundary are the repeated label words of the operator. -/
theorem chosenWidthOnePowerBoundary_labelWords
    (palette : Palette K 2)
    (chosen : ChosenActualFixedWidthOperator palette 1)
    (markers : List Unit) :
    LabelledCode.encodedWords closedVertexLabelEncoding
      (chosenWidthOnePowerBoundary palette chosen markers).cert.labelledCode =
      (List.replicate markers.length chosen.labelWords).flatten := by
  change ((chosenWidthOneIdentity palette).word
    (List.replicate markers.length chosen)).labelWords = _
  rw [ChosenActualFixedWidthOperator.word_labelWords]
  have hempty :
      (chosenWidthOneIdentity palette).labelWords = [] := by
    change LabelledCode.encodedWords closedVertexLabelEncoding
      (PaletteFlagGadget.identity palette 1).labelledCode = []
    exact paletteIdentity_labelWords_empty palette 1
  rw [hempty, List.nil_append]
  simp only [List.map_replicate,
    ChosenActualFixedWidthOperator.labelWords]

/-- The label words of the right starter boundary are those of `G` followed by one copy of the
    chosen operator's label words per marker. -/
theorem chosenWidthOneRightStarterBoundary_labelWords
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (chosen : ChosenActualFixedWidthOperator palette 1)
    (markers : List Unit) :
    LabelledCode.encodedWords closedVertexLabelEncoding
      (chosenWidthOneRightStarterBoundary palette G chosen markers).cert.labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        G.cert.labelledCode ++
      (List.replicate markers.length chosen.labelWords).flatten := by
  unfold chosenWidthOneRightStarterBoundary
  rw [relabelColour_labelWords, rotate_labelWords,
    closeAdjacentCanonical_labelWords]
  have hjoin := paletteLabelRawJuxtaposeProgram_actual_run
    G.rotate.cert (chosenWidthOnePowerBoundary palette chosen markers).rotate.cert
  have hwords := congrArg Prod.snd hjoin
  have hjoin' :
      LabelledCode.encodedWords closedVertexLabelEncoding
        (G.rotate.juxtapose
          (chosenWidthOnePowerBoundary palette chosen markers).rotate).cert.labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        G.rotate.cert.labelledCode ++
      LabelledCode.encodedWords closedVertexLabelEncoding
        (chosenWidthOnePowerBoundary palette chosen markers).rotate.cert.labelledCode := by
    simpa only [PaletteFormalBoundary.juxtapose,
      paletteLabelRawJuxtaposeProgram_run,
      paletteLabelRawWords] using hwords.symm
  rw [hjoin']
  rw [rotate_labelWords, rotate_labelWords,
    chosenWidthOnePowerBoundary_labelWords]

/-- One fixed chosen transfer-label block is copied for each physical
unary marker, after the fixed right generator's label block. -/
noncomputable def chosenWidthOneRightStarterLabelWordsProgram
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (chosen : ChosenActualFixedWidthOperator palette 1) :
    Program (List Unit) (List (List Bool))
      (listBitEncoding unitBitEncoding)
      (listBitEncoding bitstringEncoding) := by
  let input := listBitEncoding unitBitEncoding
  let labels := listBitEncoding bitstringEncoding
  let head := constant input labels
    (LabelledCode.encodedWords closedVertexLabelEncoding G.cert.labelledCode)
  let block := constant unitBitEncoding labels chosen.labelWords
  let power := (flattenFramedList bitstringEncoding).comp
    (mapFramedList block)
  exact (appendFramedList bitstringEncoding).comp (head.fanout power)

/-- The label words program computes the label words of the right starter boundary. -/
theorem chosenWidthOneRightStarterLabelWordsProgram_run
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (chosen : ChosenActualFixedWidthOperator palette 1)
    (markers : List Unit) :
    (chosenWidthOneRightStarterLabelWordsProgram palette G chosen).run markers =
      LabelledCode.encodedWords closedVertexLabelEncoding
        (chosenWidthOneRightStarterBoundary palette G chosen markers).cert.labelledCode := by
  rw [chosenWidthOneRightStarterBoundary_labelWords]
  simp only [chosenWidthOneRightStarterLabelWordsProgram,
    Program.comp_run, Program.fanout_run, appendFramedList_run,
    mapFramedList_run, flattenFramedList_run]
  have hmap : markers.map (fun _ => chosen.labelWords) =
      List.replicate markers.length chosen.labelWords := by
    induction markers with
    | nil => rfl
    | cons _ tail ih => simp only [List.map_cons, List.length_cons,
        List.replicate_succ, ih]
  change _ ++ (markers.map fun _ => chosen.labelWords).flatten = _
  rw [hmap]
  rfl

/-- The metadata printer uses the paid signature-valued starter
only for its raw shape; the palette index bytes come from fixed resources. -/
noncomputable def chosenWidthOneRightStarterMetadataProgram
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (chosen : ChosenActualFixedWidthOperator palette 1) :
    Program (List Unit) (RawShapeCode × List (List Bool))
      (listBitEncoding unitBitEncoding)
      (prodBitEncoding RawShapeCode.bitEncoding
        (listBitEncoding bitstringEncoding)) := by
  let raw := actualWidthOneRightStarterPowerProgram palette G
    signatureEncoding chosen.actual
  let shape := (actualSquareWordRawShapeProgram
    (width := 1) signatureEncoding).restrictInput.comp raw
  exact shape.fanout
    (chosenWidthOneRightStarterLabelWordsProgram palette G chosen)

/-- The metadata program computes the raw label words of the right starter boundary. -/
theorem chosenWidthOneRightStarterMetadataProgram_run
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (chosen : ChosenActualFixedWidthOperator palette 1)
    (markers : List Unit) :
    (chosenWidthOneRightStarterMetadataProgram palette G signatureEncoding
      chosen).run markers =
    paletteLabelRawWords
      (chosenWidthOneRightStarterBoundary palette G chosen markers).cert.labelledCode := by
  apply Prod.ext
  · change RawShapeCode.ofShapeCode
      ((actualWidthOneRightStarterPowerProgram palette G signatureEncoding
        chosen.actual).run markers).val.shape =
      RawShapeCode.ofShapeCode
        (chosenWidthOneRightStarterBoundary palette G chosen markers).gadget.shape
    rw [chosenWidthOneRightStarterBoundary_gadget]
  · exact chosenWidthOneRightStarterLabelWordsProgram_run palette G chosen markers

/-- Source-paid literal original-palette code. The printed bytes are the
raw shape of the paid physical starter and the fixed chosen label blocks. -/
noncomputable def chosenWidthOneRightStarterLabelledProgram
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (chosen : ChosenActualFixedWidthOperator palette 1) :
    Program (List Unit) (LabelledCode (fun _ => Bool × ℕ))
      (listBitEncoding unitBitEncoding)
      closedLabelledRawBackedBitEncoding where
  run markers :=
    (chosenWidthOneRightStarterBoundary palette G chosen markers).cert.labelledCode
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (rawFunction := (chosenWidthOneRightStarterMetadataProgram
        palette G signatureEncoding chosen).run)
      (function := fun markers =>
        (chosenWidthOneRightStarterBoundary palette G chosen markers).cert.labelledCode)
      (fun _ => rfl)
      (by
        intro markers
        rw [chosenWidthOneRightStarterMetadataProgram_run]
        exact paletteLabelRawWords_encode _)
      (chosenWidthOneRightStarterMetadataProgram
        palette G signatureEncoding chosen).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := id)
      (rawFunction := (chosenWidthOneRightStarterMetadataProgram
        palette G signatureEncoding chosen).run)
      (function := fun markers =>
        (chosenWidthOneRightStarterBoundary palette G chosen markers).cert.labelledCode)
      (fun _ => rfl)
      (by
        intro markers
        rw [chosenWidthOneRightStarterMetadataProgram_run]
        exact paletteLabelRawWords_encode _)
      (chosenWidthOneRightStarterMetadataProgram
        palette G signatureEncoding chosen).polytime

end SymPlGH.Bridge
