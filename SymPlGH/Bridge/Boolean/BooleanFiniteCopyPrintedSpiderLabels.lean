module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedSpider
public import SymPlGH.Bridge.Palette.PaletteFlagGadgetLabelList

/-!
# Palette-label rows of printed Boolean copy spiders

The fixed seed label rows and the fixed fork label row determine every
variable-arity copy spider's chosen palette labels. Each printed fork
appends precisely its own vertex labels and does not change earlier
vertex labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)

private theorem labels_relabelColour
    {n : ℕ} {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    List.ofFn (diagram.relabelColour h).cert.labels =
      List.ofFn diagram.cert.labels := by
  cases h
  rfl

private theorem labels_castPortCount
    {m n : ℕ} {word : Fin m → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (h : m = n) :
    List.ofFn (diagram.castPortCount h).cert.labels =
      List.ofFn diagram.cert.labels :=
  PaletteFlagGadget.labelsList_castPortCount diagram.cert h

private theorem labels_castUniform
    {m n : ℕ} (diagram : PaletteFormalBoundary palette
      (fun _ : Fin m => true)) (h : m = n) :
    List.ofFn (diagram.castUniform true h).cert.labels =
      List.ofFn diagram.cert.labels := by
  unfold PaletteFormalBoundary.castUniform
  rw [labels_relabelColour, labels_castPortCount]

private theorem labels_closeMiddleCanonical
    {a b : ℕ} {word : Fin ((a + b) + 2) → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (ha : 0 < a)
    (hcolour : word (middlePairFirst a b) ≠
      word (middlePairSecond a b)) :
    List.ofFn (diagram.closeMiddleCanonical ha hcolour).cert.labels =
      List.ofFn diagram.cert.labels := by
  unfold PaletteFormalBoundary.closeMiddleCanonical
    PaletteFormalBoundary.closeAdjacentCanonical
  rw [labels_relabelColour]
  change List.ofFn
      (diagram.cert.closePair
        (middlePairFirst a b) (middlePairSecond a b)
        (middlePair_distinct a b)
        (diagram.boundaryColour_ne_of_word_ne
          (middlePairFirst a b) (middlePairSecond a b) hcolour)).labels = _
  rfl

private theorem labels_lastFirstJoin
    {a b : ℕ} (ha : 0 < a)
    (headWord : Fin a → Bool) (suffix : Fin b → Bool)
    (first : PaletteFormalBoundary palette (Fin.snoc headWord true))
    (second : PaletteFormalBoundary palette (Fin.cons false suffix)) :
    List.ofFn (lastFirstPositiveNegativeJoin ha palette
      headWord suffix first second).cert.labels =
      List.ofFn first.cert.labels ++ List.ofFn second.cert.labels := by
  unfold lastFirstPositiveNegativeJoin
  rw [labels_relabelColour]
  rw [labels_closeMiddleCanonical]
  rw [labels_relabelColour]
  rw [labels_castPortCount]
  exact PaletteFlagGadget.labelsList_juxtapose first.cert second.cert

/-- The chosen palette labels of one actual printed fork step are the
old labels followed by the fixed fork's labels. -/
theorem printedCopyStep_labels
    (a : ℕ) (ha : 0 < a)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (a + 1) => true)) :
    List.ofFn (printedCopyStep palette resource a ha old).cert.labels =
      List.ofFn old.cert.labels ++
        List.ofFn (resource.forkBoundary palette).cert.labels := by
  unfold printedCopyStep
  rw [labels_relabelColour]
  rw [labels_lastFirstJoin]
  rw [labels_relabelColour, labels_relabelColour]

/-- Every recursive printed-spider step appends exactly the fixed
fork's chosen palette labels. -/
theorem printedCopySpider_labels_more (n : ℕ) :
    List.ofFn (printedCopySpider palette resource (n + 2)).cert.labels =
      List.ofFn
          (printedCopySpider palette resource (n + 1)).cert.labels ++
        List.ofFn (resource.forkBoundary palette).cert.labels := by
  rw [printedCopySpider_more]
  rw [labels_castUniform]
  exact printedCopyStep_labels palette resource (n + 1)
    (Nat.zero_lt_succ n)
    (printedCopySpider palette resource (n + 1))

end SymPlGH.Bridge
