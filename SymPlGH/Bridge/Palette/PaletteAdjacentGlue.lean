module

public import SymPlGH.Bridge.Palette.PaletteBlockRotation
public import SymPlGH.Bridge.Palette.PaletteReinterpretClosure
public import SymPlGH.Diagram.OrderedGadgetAdjacentPairPlanarity
public import SymPlGH.Diagram.OrderedGadgetBinary

/-!
# Actual adjacent gluing of an arbitrary typed palette boundary

Two consecutive exposed ports with opposite boundary colours can be
joined physically. The third-port witness is the precise hypothesis of
the established componentwise planarity theorem. The two-port case has
its own planar closing theorem. The resulting boundary word is exactly
the original word with the selected positions deleted.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Diagram.HalfEdge

namespace PaletteFormalBoundary

variable {F L : Type} [Field F] [Field L] {d n : ℕ}
variable {palette : Palette F d} {word : Fin n → Bool}

/-- Opposite colours at typed ports are exactly the opposite-colour
certificate required by physical pair gluing. -/
theorem boundaryColour_ne_of_word_ne
    (diagram : PaletteFormalBoundary palette word)
    (first second : Fin n) (hcolour : word first ≠ word second) :
    diagram.cert.boundaryColour (diagram.gadget.codePort first) ≠
      diagram.cert.boundaryColour (diagram.gadget.codePort second) := by
  change diagram.cert.typedColour first ≠ diagram.cert.typedColour second
  rw [diagram.word]
  exact hcolour

/-- The certified word after physically closing the selected pair. -/
def closedPairWord
    (diagram : PaletteFormalBoundary palette word)
    (first second : Fin n) (hdistinct : first ≠ second)
    (hcolour : word first ≠ word second) :
    Fin (n - 2) → Bool :=
  (diagram.cert.closePair first second hdistinct
    (diagram.boundaryColour_ne_of_word_ne first second hcolour)).typedColour

/-- Delete two selected positions from an ordered boundary word while
retaining the relative order of all surviving ports. -/
def deleteBoundaryWord
    (word : Fin n → Bool)
    (first second : Fin n) (hdistinct : first ≠ second) :
    Fin (n - 2) → Bool :=
  fun port => word
    ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      first second hdistinct).symm port).val

/-- The surviving colours are exactly the old colours at the two-deletion
survivor indices. In particular the output word depends only on the input
word and the removed typed positions. -/
theorem closedPairWord_eq_deleted
    (diagram : PaletteFormalBoundary palette word)
    (first second : Fin n) (hdistinct : first ≠ second)
    (hcolour : word first ≠ word second) :
    diagram.closedPairWord first second hdistinct hcolour =
      deleteBoundaryWord word first second hdistinct := by
  funext port
  simp only [closedPairWord, deleteBoundaryWord,
    PaletteFlagGadget.typedColour]
  let survivor :=
    ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      first second hdistinct).symm port).val
  have hword := congrFun diagram.word survivor
  rw [← hword]
  change diagram.cert.boundaryColour
      ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
        (diagram.gadget.codePort first)
        (diagram.gadget.codePort second)
        (diagram.gadget.codePort_ne hdistinct)).symm
          ((diagram.gadget.closePair first second hdistinct).codePort port)).val =
    diagram.cert.boundaryColour (diagram.gadget.codePort survivor)
  congr 1
  apply Fin.ext
  rcases diagram with ⟨gadget, hplanar, cert, hwordDiagram⟩
  rcases gadget with ⟨shape, hcount, hwell, signatures⟩
  cases hcount
  let g : OrderedGadget F d shape.boundaryCount :=
    ⟨shape, rfl, hwell, signatures⟩
  change (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      (g.codePort first) (g.codePort second)
      (g.codePort_ne hdistinct)).symm
      ((g.closePair first second hdistinct).codePort port)).val).val =
    (g.codePort survivor).val
  have hp : g.codePort first = first := by
    apply Fin.ext
    exact PaletteFlagGadget.codePort_val first
  have hq : g.codePort second = second := by
    apply Fin.ext
    exact PaletteFlagGadget.codePort_val second
  have hnew : (g.closePair first second hdistinct).codePort port = port := by
    apply Fin.ext
    exact PaletteFlagGadget.codePort_val port
  rw [hnew]
  cases hp
  cases hq
  change
    (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
        first second hdistinct).symm port).val).val =
      (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
        first second hdistinct).symm port).val).val
  rfl

/-- Close an adjacent opposite-colour pair in an actual planar palette
diagram. A distinct predecessor of the first port certifies the planar
adjacency configuration, including arbitrary mixed colour words. -/
def closeAdjacent
    (diagram : PaletteFormalBoundary palette word)
    (first second third : Fin n)
    (hdistinct : first ≠ second)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    (hfirst : (finRotate n).symm first = third)
    (hsecond : (finRotate n).symm second = first)
    (hcolour : word first ≠ word second) :
    PaletteFormalBoundary palette
      (diagram.closedPairWord first second hdistinct hcolour) where
  gadget := diagram.gadget.closePair first second hdistinct
  planar := diagram.gadget.closePair_adjacent_isComponentwiseOuterPlane
    first second third hdistinct hthirdFirst hthirdSecond
    hfirst hsecond diagram.planar
  cert := diagram.cert.closePair first second hdistinct
    (diagram.boundaryColour_ne_of_word_ne first second hcolour)
  word := rfl

/-- The fixed output word for adjacent gluing is the deletion of the
original word, independent of the source diagram's internal shape. -/
def closeAdjacentCanonical
    (diagram : PaletteFormalBoundary palette word)
    (first second third : Fin n)
    (hdistinct : first ≠ second)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    (hfirst : (finRotate n).symm first = third)
    (hsecond : (finRotate n).symm second = first)
    (hcolour : word first ≠ word second) :
    PaletteFormalBoundary palette
      (deleteBoundaryWord word first second hdistinct) :=
  (diagram.closeAdjacent first second third hdistinct
    hthirdFirst hthirdSecond hfirst hsecond hcolour).relabelColour
      (diagram.closedPairWord_eq_deleted first second hdistinct hcolour)

/-- Actual adjacent gluing has exactly the ordinary contraction value
on every surviving boundary assignment. -/
theorem sourceValue_closeAdjacent
    (diagram : PaletteFormalBoundary palette word)
    (first second third : Fin n)
    (hdistinct : first ≠ second)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    (hfirst : (finRotate n).symm first = third)
    (hsecond : (finRotate n).symm second = first)
    (hcolour : word first ≠ word second)
    (assignment : Fin (n - 2) → Domain d) :
    (diagram.closeAdjacent first second third hdistinct
        hthirdFirst hthirdSecond hfirst hsecond hcolour).sourceValue
        assignment =
      contractBoundaryPair diagram.sourceValue first second
        (assignment ∘
          SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct) := by
  exact diagram.gadget.evaluate_closePair
    first second hdistinct assignment

/-- Closing two consecutive exposed ports contracts the boundary value over their shared state,
    with the survivors in canonical order. -/
@[simp] theorem sourceValue_closeAdjacentCanonical
    (diagram : PaletteFormalBoundary palette word)
    (first second third : Fin n)
    (hdistinct : first ≠ second)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    (hfirst : (finRotate n).symm first = third)
    (hsecond : (finRotate n).symm second = first)
    (hcolour : word first ≠ word second)
    (assignment : Fin (n - 2) → Domain d) :
    (diagram.closeAdjacentCanonical first second third hdistinct
        hthirdFirst hthirdSecond hfirst hsecond hcolour).sourceValue
        assignment =
      contractBoundaryPair diagram.sourceValue first second
        (assignment ∘
          SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct) := by
  rw [closeAdjacentCanonical, sourceValue_relabelColour]
  exact diagram.sourceValue_closeAdjacent first second third
    hdistinct hthirdFirst hthirdSecond hfirst hsecond hcolour assignment

/-- The same labelled physical closure has the same contraction formula
under any target palette with the same arity profile. -/
theorem targetValue_closeAdjacent
    (target : Palette L d)
    (diagram : PaletteFormalBoundary palette word)
    (first second third : Fin n)
    (hdistinct : first ≠ second)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    (hfirst : (finRotate n).symm first = third)
    (hsecond : (finRotate n).symm second = first)
    (hcolour : word first ≠ word second)
    (assignment : Fin (n - 2) → Domain d) :
    (diagram.closeAdjacent first second third hdistinct
        hthirdFirst hthirdSecond hfirst hsecond hcolour).targetValue
        target assignment =
      contractBoundaryPair (diagram.targetValue target) first second
        (assignment ∘
          SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct) := by
  change
    ((diagram.cert.closePair first second hdistinct
        (diagram.boundaryColour_ne_of_word_ne first second hcolour))
      |>.reinterpretedGadget target).evaluate assignment = _
  rw [PaletteFlagGadget.reinterpretedGadget_closePair]
  exact (diagram.cert.reinterpretedGadget target).evaluate_closePair
    first second hdistinct assignment

/-- If `first` and `second` are adjacent boundary points of different colours, the target value
    after closing them canonically is the target value contracted over the pair `first`, `second`,
    with the remaining points reindexed. -/
@[simp] theorem targetValue_closeAdjacentCanonical
    (target : Palette L d)
    (diagram : PaletteFormalBoundary palette word)
    (first second third : Fin n)
    (hdistinct : first ≠ second)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    (hfirst : (finRotate n).symm first = third)
    (hsecond : (finRotate n).symm second = first)
    (hcolour : word first ≠ word second)
    (assignment : Fin (n - 2) → Domain d) :
    (diagram.closeAdjacentCanonical first second third hdistinct
        hthirdFirst hthirdSecond hfirst hsecond hcolour).targetValue
        target assignment =
      contractBoundaryPair (diagram.targetValue target) first second
        (assignment ∘
          SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct) := by
  rw [closeAdjacentCanonical, targetValue_relabelColour]
  exact diagram.targetValue_closeAdjacent target first second third
    hdistinct hthirdFirst hthirdSecond hfirst hsecond hcolour assignment

/-- The two exposed ports of a binary actual diagram may also be closed
when there is no third boundary port. -/
def closeBinary
    {word : Fin 2 → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (hcolour : word 0 ≠ word 1) :
    PaletteFormalBoundary palette
      (diagram.closedPairWord 0 1 (by decide) hcolour) where
  gadget := diagram.gadget.closePair 0 1 (by decide)
  planar := diagram.gadget.closePair_binary_isComponentwiseOuterPlane
    diagram.planar
  cert := diagram.cert.closePair 0 1 (by decide)
    (diagram.boundaryColour_ne_of_word_ne 0 1 hcolour)
  word := rfl

/-- Binary closing has the same canonical deleted word as the general
adjacent operation. -/
def closeBinaryCanonical
    {word : Fin 2 → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (hcolour : word 0 ≠ word 1) :
    PaletteFormalBoundary palette
      (deleteBoundaryWord word 0 1 (by decide)) :=
  (diagram.closeBinary hcolour).relabelColour
    (diagram.closedPairWord_eq_deleted 0 1 (by decide) hcolour)

/-- Closing two adjacent ports contracts the source value on that pair. -/
theorem sourceValue_closeBinary
    {word : Fin 2 → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (hcolour : word 0 ≠ word 1)
    (assignment : Fin 0 → Domain d) :
    (diagram.closeBinary hcolour).sourceValue assignment =
      contractBoundaryPair diagram.sourceValue 0 1
        (assignment ∘
          SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            0 1 (by decide)) := by
  exact diagram.gadget.evaluate_closePair 0 1 (by decide) assignment

/-- Closing two adjacent ports contracts the target value on that pair. -/
theorem targetValue_closeBinary
    {word : Fin 2 → Bool}
    (target : Palette L d)
    (diagram : PaletteFormalBoundary palette word)
    (hcolour : word 0 ≠ word 1)
    (assignment : Fin 0 → Domain d) :
    (diagram.closeBinary hcolour).targetValue target assignment =
      contractBoundaryPair (diagram.targetValue target) 0 1
        (assignment ∘
          SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            0 1 (by decide)) := by
  change
    ((diagram.cert.closePair 0 1 (by decide)
        (diagram.boundaryColour_ne_of_word_ne 0 1 hcolour))
      |>.reinterpretedGadget target).evaluate assignment = _
  rw [PaletteFlagGadget.reinterpretedGadget_closePair]
  exact (diagram.cert.reinterpretedGadget target).evaluate_closePair
    0 1 (by decide) assignment

/-- Closing the two ports of a two-port boundary of opposite colours gives the trace of its value. -/
@[simp] theorem sourceValue_closeBinaryCanonical
    {word : Fin 2 → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (hcolour : word 0 ≠ word 1)
    (assignment : Fin 0 → Domain d) :
    (diagram.closeBinaryCanonical hcolour).sourceValue assignment =
      contractBoundaryPair diagram.sourceValue 0 1
        (assignment ∘
          SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            0 1 (by decide)) := by
  rw [closeBinaryCanonical, sourceValue_relabelColour]
  exact diagram.sourceValue_closeBinary hcolour assignment

/-- If the two boundary points of a binary diagram have different colours, the target value after
    closing them is the target value contracted over the pair `0`, `1`. -/
@[simp] theorem targetValue_closeBinaryCanonical
    {word : Fin 2 → Bool}
    (target : Palette L d)
    (diagram : PaletteFormalBoundary palette word)
    (hcolour : word 0 ≠ word 1)
    (assignment : Fin 0 → Domain d) :
    (diagram.closeBinaryCanonical hcolour).targetValue target assignment =
      contractBoundaryPair (diagram.targetValue target) 0 1
        (assignment ∘
          SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            0 1 (by decide)) := by
  rw [closeBinaryCanonical, targetValue_relabelColour]
  exact diagram.targetValue_closeBinary target hcolour assignment

end PaletteFormalBoundary

end SymPlGH.Bridge
