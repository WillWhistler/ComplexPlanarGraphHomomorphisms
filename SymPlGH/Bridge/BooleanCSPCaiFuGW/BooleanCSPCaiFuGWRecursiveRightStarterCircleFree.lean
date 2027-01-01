module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterLabelledWitness
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCapBound
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedAdjacentLabel

/-! Circle counts of the exact width-one physical starter fold. -/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.TM2ThreadedListFold
variable {K : Type} [Field K]

omit [Field K] in
private theorem widthOne_verticalCompose_circles
    (first second : OrderedGadget K 2 (1 + 1)) :
    (first.verticalCompose second).shape.circles =
      first.shape.circles + second.shape.circles := by
  change (first.series second).shape.circles = _
  exact OrderedGadget.series_circles first second

/-- The width-one identity with its chosen realization. -/
def chosenWidthOneIdentity (palette : Palette K 2) :
    ChosenActualFixedWidthOperator palette 1 where
  actual := actualFixedPowerInitial palette 1
  certificate := PaletteFlagGadget.identity palette 1
  standard := PaletteFlagGadget.identity_isStandard palette 1

/-- The fixed power program on `m` markers returns the width-one prefix cap and the chosen word
    made of `m` copies of the chosen operator. -/
theorem actualFixedPowerProgram_chosenWord
    (palette : Palette K 2)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (chosen : ChosenActualFixedWidthOperator palette 1)
    (markers : List Unit) :
    (actualFixedPowerProgram palette signatureEncoding 1 chosen.actual).run markers =
      (actualPaletteWordPrefixCap palette signatureEncoding 1 4
          chosen.actual.val.itemCount markers.length,
        (ChosenActualFixedWidthOperator.word
          (chosenWidthOneIdentity palette)
          (List.replicate markers.length chosen)).actual.asAnyWidth) := by
  rw [actualFixedPowerProgram_run]
  simp only [mul_one]
  let entries := List.replicate markers.length chosen.actual
  have hentries : ∀ entry ∈ entries,
      entry.val.itemCount ≤ chosen.actual.val.itemCount := by
    intro entry hentry
    have heq : entry = chosen.actual := (List.mem_replicate.mp hentry).2
    subst entry
    exact le_refl _
  have hprefix : ∀ consumed remaining,
      entries.map ActualPaletteFixedWidthOperator.asAnyWidth =
        consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette signatureEncoding).size
        (stateAfter
          (actualPaletteAnyWidthWordStepProgram palette signatureEncoding).run
          (actualFixedPowerInitial palette 1).asAnyWidth consumed) ≤
        actualPaletteWordPrefixCap palette signatureEncoding 1 4
          chosen.actual.val.itemCount markers.length := by
    intro consumed remaining hsplit
    have h := actualPaletteWordPrefixCap_covers palette signatureEncoding
      1 4 chosen.actual.val.itemCount
      (actualFixedPowerInitial palette 1) entries
      (by rw [actualFixedPowerInitial_itemCount]) hentries
      consumed remaining hsplit
    simpa only [entries, List.length_replicate] using h
  have hentriesMap : entries.map ActualPaletteFixedWidthOperator.asAnyWidth =
      List.replicate markers.length chosen.actual.asAnyWidth := by
    simp [entries]
  rw [← hentriesMap]
  rw [actualPaletteAnyWidthWordCappedFoldProgram_run_of_prefixBound
    palette signatureEncoding
    (actualPaletteWordPrefixCap palette signatureEncoding 1 4
      chosen.actual.val.itemCount markers.length)
    (actualFixedPowerInitial palette 1).asAnyWidth
    (entries.map ActualPaletteFixedWidthOperator.asAnyWidth)
    hprefix]
  rw [foldWords_eq_stateAfter]
  congr 1
  have hword := ChosenActualFixedWidthOperator.word_actual
    signatureEncoding (chosenWidthOneIdentity palette)
      (List.replicate markers.length chosen)
  simpa only [chosenWidthOneIdentity, List.map_replicate, entries,
    List.map_replicate, List.length_replicate] using hword.symm

private theorem chosenWidthOneWord_circles
    (palette : Palette K 2)
    (initial : ChosenActualFixedWidthOperator palette 1)
    (entries : List (ChosenActualFixedWidthOperator palette 1)) :
    (initial.word entries).actual.val.shape.circles =
      initial.actual.val.shape.circles +
        (entries.map fun entry => entry.actual.val.shape.circles).sum := by
  induction entries generalizing initial with
  | nil => simp [ChosenActualFixedWidthOperator.word]
  | cons entry rest ih =>
      rw [ChosenActualFixedWidthOperator.word, ih]
      rw [ChosenActualFixedWidthOperator.verticalCompose_actual,
        widthOne_verticalCompose_circles]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The power word of a width-one operator has the number of markers times its circles. -/
theorem chosenWidthOnePower_circles
    (palette : Palette K 2)
    (chosen : ChosenActualFixedWidthOperator palette 1)
    (markers : List Unit) :
    ((chosenWidthOneIdentity palette).word
      (List.replicate markers.length chosen)).actual.val.shape.circles =
      markers.length * chosen.actual.val.shape.circles := by
  rw [chosenWidthOneWord_circles]
  have hidentity :
      (chosenWidthOneIdentity palette).actual.val.shape.circles = 0 := rfl
  simp [hidentity]

/-- A width-one operator with its chosen realization. -/
noncomputable def chosenWidthOneEntry
    (palette : Palette K 2)
    (entry : ActualPaletteFixedWidthOperator palette 1) :
    ChosenActualFixedWidthOperator palette 1 where
  actual := entry
  certificate := Classical.choose entry.property.2
  standard := Classical.choose_spec entry.property.2

/-- The width-one fixed power boundary on `markers` has `markers.length` times as many closed
    circles as the operator's shape. -/
theorem actualFixedPowerWidthOneProgram_circles
    (palette : Palette K 2)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (entry : ActualPaletteFixedWidthOperator palette 1)
    (markers : List Unit) :
    ((actualFixedPowerWidthOneProgram palette signatureEncoding entry).run
      markers).gadget.shape.circles =
      markers.length * entry.val.shape.circles := by
  let chosen := chosenWidthOneEntry palette entry
  let input := (actualFixedPowerWidthOneProgram palette signatureEncoding entry).run
    markers
  have hrun := actualFixedPowerProgram_chosenWord palette signatureEncoding
    chosen markers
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
  rw [← hinputGadget] at hfixed
  rw [hfixed, chosenWidthOnePower_circles]
  rfl

private theorem corolla_boundaryVertexEnded (n : ℕ) :
    (ShapeCode.corolla n).BoundaryVertexEnded := by
  intro boundary
  refine ⟨0, Fin.rev boundary, ?_⟩
  change (Fin.addCases (fun port : Fin n => Fin.natAdd n port)
      (fun other : Fin n => Fin.castAdd n other)
      (Fin.natAdd n (Fin.rev boundary))) = Fin.castAdd n (Fin.rev boundary)
  exact Fin.addCases_right _

private theorem paletteCorollaAtArity_boundaryVertexEnded
    (palette : Palette K 2) (side : Bool)
    (index : Fin (paletteSide palette side).length)
    (arity : ℕ)
    (harity : ((paletteSide palette side).get index).arity = arity) :
    (PaletteFormalBoundary.paletteCorollaBoundaryAtArity palette side index
      arity harity).gadget.shape.BoundaryVertexEnded := by
  cases harity
  exact corolla_boundaryVertexEnded _

/-- Attaching a box to the last port keeps every boundary port ending at a vertex. -/
theorem attachLast_boundaryVertexEnded
    (palette : Palette K 2) {n : ℕ}
    {hostWord : Fin (n + 1) → Bool} {boxWord : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette hostWord)
    (box : PaletteFormalBoundary palette boxWord)
    (hcolour : hostWord (Fin.last n) ≠ boxWord 0)
    (hhost : host.gadget.shape.BoundaryVertexEnded)
    (hbox : box.gadget.shape.BoundaryVertexEnded) :
    (host.attachTwoPortAtLast box hcolour).gadget.shape.BoundaryVertexEnded := by
  unfold PaletteFormalBoundary.attachTwoPortAtLast
    PaletteFormalBoundary.attachTwoPortAtLastRaw
  apply OrderedGadget.castPortCount_boundaryVertexEnded
  apply PaletteFormalBoundary.rotate_boundaryVertexEnded
  apply PaletteFormalBoundary.closeAdjacentCanonical_boundaryVertexEnded
  exact PaletteFormalBoundary.juxtapose_boundaryVertexEnded host box hhost hbox

/-- Attaching a box to the last port adds the circles of the parts and no new ones. -/
theorem attachLast_circles
    (palette : Palette K 2) {n : ℕ}
    {hostWord : Fin (n + 1) → Bool} {boxWord : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette hostWord)
    (box : PaletteFormalBoundary palette boxWord)
    (hcolour : hostWord (Fin.last n) ≠ boxWord 0)
    (hhost : host.gadget.shape.BoundaryVertexEnded)
    (hbox : box.gadget.shape.BoundaryVertexEnded) :
    (host.attachTwoPortAtLast box hcolour).gadget.shape.circles =
      host.gadget.shape.circles + box.gadget.shape.circles := by
  unfold PaletteFormalBoundary.attachTwoPortAtLast
    PaletteFormalBoundary.attachTwoPortAtLastRaw
  rw [PaletteFormalBoundary.castPortCount_circles,
    PaletteFormalBoundary.rotate_circles]
  rw [PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded
    (hended := PaletteFormalBoundary.juxtapose_boundaryVertexEnded
      host box hhost hbox)]
  exact PaletteFormalBoundary.juxtapose_circles host box

/-- Attaching a box to the first port keeps every boundary port ending at a vertex. -/
theorem attachFirst_boundaryVertexEnded
    (palette : Palette K 2) {n : ℕ}
    {hostWord : Fin (n + 1) → Bool} {boxWord : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette hostWord)
    (box : PaletteFormalBoundary palette boxWord)
    (hcolour : hostWord 0 ≠ boxWord 0)
    (hhost : host.gadget.shape.BoundaryVertexEnded)
    (hbox : box.gadget.shape.BoundaryVertexEnded) :
    (host.attachTwoPortAtFirst box hcolour).gadget.shape.BoundaryVertexEnded := by
  unfold PaletteFormalBoundary.attachTwoPortAtFirst
  apply PaletteFormalBoundary.relabelColour_boundaryVertexEnded
  apply attachLast_boundaryVertexEnded palette
  · exact host.gadget.relabel_boundaryVertexEnded (finRotate (n + 1)).symm
      hhost
  · exact hbox

/-- Attaching a box to the first port adds the circles of the parts and no new ones. -/
theorem attachFirst_circles
    (palette : Palette K 2) {n : ℕ}
    {hostWord : Fin (n + 1) → Bool} {boxWord : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette hostWord)
    (box : PaletteFormalBoundary palette boxWord)
    (hcolour : hostWord 0 ≠ boxWord 0)
    (hhost : host.gadget.shape.BoundaryVertexEnded)
    (hbox : box.gadget.shape.BoundaryVertexEnded) :
    (host.attachTwoPortAtFirst box hcolour).gadget.shape.circles =
      host.gadget.shape.circles + box.gadget.shape.circles := by
  unfold PaletteFormalBoundary.attachTwoPortAtFirst
  rw [PaletteFormalBoundary.relabelColour_circles]
  rw [attachLast_circles palette _ _ _]
  · rfl
  · exact host.gadget.relabel_boundaryVertexEnded
      (finRotate (n + 1)).symm hhost
  · exact hbox

private theorem threeEq_boundaryVertexEnded (a b : K) :
    (guoWilliamsF2EqThree a b).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsF2EqThree
  exact paletteCorollaAtArity_boundaryVertexEnded _ _ _ _ _

private theorem generator_boundaryVertexEnded (a b : K) :
    (guoWilliamsF2GeneratorBoundary a b).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsF2GeneratorBoundary
  exact paletteCorollaAtArity_boundaryVertexEnded _ _ _ _ _

private theorem f2First_boundaryVertexEnded (a b : K) :
    (guoWilliamsF2First a b).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsF2First
  exact attachLast_boundaryVertexEnded _ _ _ _
    (threeEq_boundaryVertexEnded a b) (generator_boundaryVertexEnded a b)

private theorem f2Pair_boundaryVertexEnded (a b : K) :
    (guoWilliamsF2Pair a b).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsF2Pair
  exact PaletteFormalBoundary.juxtapose_boundaryVertexEnded _ _
    (f2First_boundaryVertexEnded a b) (threeEq_boundaryVertexEnded a b)

private theorem f2Three_circles (a b : K) :
    (guoWilliamsF2ActualBoundary a b).gadget.shape.circles = 0 := by
  unfold guoWilliamsF2ActualBoundary guoWilliamsF2Closed
  rw [PaletteFormalBoundary.relabelColour_circles]
  rw [PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded
    (hended := f2Pair_boundaryVertexEnded a b)]
  unfold guoWilliamsF2Pair
  rw [PaletteFormalBoundary.juxtapose_circles]
  unfold guoWilliamsF2First
  rw [attachLast_circles _ _ _ _
    (threeEq_boundaryVertexEnded a b) (generator_boundaryVertexEnded a b)]
  unfold guoWilliamsF2EqThree guoWilliamsF2GeneratorBoundary
  simp only [PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles,
    add_zero]

private theorem generator_circles (a b : K) :
    (guoWilliamsF2GeneratorBoundary a b).gadget.shape.circles = 0 := by
  unfold guoWilliamsF2GeneratorBoundary
  exact PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _

private theorem fourEq_boundaryVertexEnded (a b : K) :
    (guoWilliamsF2DegreeFourEq a b).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsF2DegreeFourEq
  exact paletteCorollaAtArity_boundaryVertexEnded _ _ _ _ _

private theorem fourEq_circles (a b : K) :
    (guoWilliamsF2DegreeFourEq a b).gadget.shape.circles = 0 := by
  unfold guoWilliamsF2DegreeFourEq
  exact PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _

private theorem f2FourFirst_boundaryVertexEnded (a b : K) :
    (guoWilliamsF2DegreeFourFirst a b).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsF2DegreeFourFirst
  exact attachLast_boundaryVertexEnded _ _ _ _
    (fourEq_boundaryVertexEnded a b) (generator_boundaryVertexEnded a b)

private theorem f2FourSecond_boundaryVertexEnded (a b : K) :
    (guoWilliamsF2DegreeFourSecond a b).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsF2DegreeFourSecond
  exact attachLast_boundaryVertexEnded _ _ _ _
    (f2FourFirst_boundaryVertexEnded a b) (generator_boundaryVertexEnded a b)

private theorem f2FourPair_boundaryVertexEnded (a b : K) :
    (guoWilliamsF2DegreeFourPair a b).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsF2DegreeFourPair
  exact PaletteFormalBoundary.juxtapose_boundaryVertexEnded _ _
    (f2FourSecond_boundaryVertexEnded a b) (fourEq_boundaryVertexEnded a b)

private theorem f2FourClosedFirst_boundaryVertexEnded (a b : K) :
    (guoWilliamsF2DegreeFourClosedFirst a b).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsF2DegreeFourClosedFirst
  apply PaletteFormalBoundary.closeAdjacentCanonical_boundaryVertexEnded
  exact f2FourPair_boundaryVertexEnded a b

private theorem f2Four_boundaryVertexEnded (a b : K) :
    (guoWilliamsF2DegreeFourActualBoundary a b).gadget.shape.BoundaryVertexEnded :=
  (guoWilliamsF2DegreeFourActualBoundary a b).uniform_boundaryVertexEnded

private theorem f2FourFirst_circles (a b : K) :
    (guoWilliamsF2DegreeFourFirst a b).gadget.shape.circles = 0 := by
  unfold guoWilliamsF2DegreeFourFirst
  rw [attachLast_circles _ _ _ _
    (fourEq_boundaryVertexEnded a b) (generator_boundaryVertexEnded a b)]
  rw [fourEq_circles, generator_circles]

private theorem f2FourSecond_circles (a b : K) :
    (guoWilliamsF2DegreeFourSecond a b).gadget.shape.circles = 0 := by
  unfold guoWilliamsF2DegreeFourSecond
  rw [attachLast_circles _ _ _ _
    (f2FourFirst_boundaryVertexEnded a b) (generator_boundaryVertexEnded a b)]
  rw [f2FourFirst_circles, generator_circles]

private theorem f2FourPair_circles (a b : K) :
    (guoWilliamsF2DegreeFourPair a b).gadget.shape.circles = 0 := by
  unfold guoWilliamsF2DegreeFourPair
  rw [PaletteFormalBoundary.juxtapose_circles,
    f2FourSecond_circles, fourEq_circles]

private theorem f2FourClosedFirst_circles (a b : K) :
    (guoWilliamsF2DegreeFourClosedFirst a b).gadget.shape.circles = 0 := by
  unfold guoWilliamsF2DegreeFourClosedFirst
  rw [PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded
    (hended := f2FourPair_boundaryVertexEnded a b)]
  exact f2FourPair_circles a b

private theorem f2FourClosedSecond_circles (a b : K) :
    (guoWilliamsF2DegreeFourClosedSecond a b).gadget.shape.circles = 0 := by
  unfold guoWilliamsF2DegreeFourClosedSecond
  rw [PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded
    (hended := f2FourClosedFirst_boundaryVertexEnded a b)]
  exact f2FourClosedFirst_circles a b

private theorem f2Four_circles (a b : K) :
    (guoWilliamsF2DegreeFourActualBoundary a b).gadget.shape.circles = 0 := by
  unfold guoWilliamsF2DegreeFourActualBoundary
  rw [PaletteFormalBoundary.relabelColour_circles]
  rw [f2FourClosedSecond_circles]

private theorem BFour_boundaryVertexEnded (a b : K) :
    (guoWilliamsRecursiveBFour a b).gadget.shape.BoundaryVertexEnded :=
  (guoWilliamsRecursiveBFour a b).uniform_boundaryVertexEnded

private theorem BFour_circles (a b : K) :
    (guoWilliamsRecursiveBFour a b).gadget.shape.circles = 0 := by
  unfold guoWilliamsRecursiveBFour guoWilliamsRecursiveBFourRaw
  rw [PaletteFormalBoundary.relabelColour_circles]
  rw [PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded
    (hended := attachFirst_boundaryVertexEnded _ _ _ _
      (f2Four_boundaryVertexEnded a b) (generator_boundaryVertexEnded a b))]
  rw [attachFirst_circles _ _ _ _
    (f2Four_boundaryVertexEnded a b) (generator_boundaryVertexEnded a b)]
  rw [f2Four_circles, generator_circles]

private theorem fourTransfer_circles (a b : K) :
    (guoWilliamsFourRecursiveTransfer a b).val.shape.circles = 0 := by
  change (guoWilliamsFourRecursiveTransferBoundary a b).gadget.shape.circles = 0
  unfold guoWilliamsFourRecursiveTransferBoundary
  rw [PaletteFormalBoundary.relabelColour_circles]
  rw [attachFirst_circles _ _ _ _
    (BFour_boundaryVertexEnded a b) (generator_boundaryVertexEnded a b)]
  rw [BFour_circles, generator_circles]

/-- The actual degree-three `F₂` boundary has no free circles. -/
theorem guoWilliamsF2ActualBoundary_circles_zero (a b : K) :
    (guoWilliamsF2ActualBoundary a b).gadget.shape.circles = 0 :=
  f2Three_circles a b

/-- The degree-four boundary has no closed circles. -/
theorem guoWilliamsF2DegreeFourActualBoundary_circles_zero (a b : K) :
    (guoWilliamsF2DegreeFourActualBoundary a b).gadget.shape.circles = 0 :=
  f2Four_circles a b

/-- The generator boundary has no closed circles. -/
theorem guoWilliamsF2GeneratorBoundary_circles_zero (a b : K) :
    (guoWilliamsF2GeneratorBoundary a b).gadget.shape.circles = 0 :=
  generator_circles a b

/-- The paid degree-four `(G·B₄)^i·G` right starter has no free circles
for every source-paid unary marker list. -/
theorem guoWilliamsFourRightStarterPowerProgram_circles_zero
    (a b : K)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (markers : List Unit) :
    ((actualWidthOneRightStarterPowerProgram (guoWilliamsF2Palette a b)
      (guoWilliamsF2GeneratorBoundary a b) signatureEncoding
      (guoWilliamsFourRecursiveTransfer a b)).run markers).val.shape.circles =
      0 := by
  rw [actualWidthOneRightStarterPowerProgram_circles,
    actualFixedPowerWidthOneProgram_circles,
    generator_circles, fourTransfer_circles]
  simp

end SymPlGH.Bridge
