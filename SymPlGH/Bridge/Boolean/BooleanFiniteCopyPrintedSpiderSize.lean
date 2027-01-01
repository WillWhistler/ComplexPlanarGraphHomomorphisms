module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedSpider
public import SymPlGH.Bridge.Group.GroupNeutralCableSpiderSize
public import SymPlGH.Bridge.Boolean.BooleanFiniteCopySpiderEncoding

/-!
# Linear structural size of printed Boolean copy spiders

The positive-head printed step adds one fixed fork. The two fixed
seeds cover degrees zero and one. This provides a uniform item-count
envelope for every intermediate printed spider.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)

/-- The largest item count of the printed copy spiders. -/
def printedCopySeedItemCount : ℕ :=
  max (spider palette resource 0).gadget.itemCount
    (spider palette resource 1).gadget.itemCount

/-- A printed copy step adds at most the size of a fork to the gadget. -/
theorem printedCopyStep_itemCount_le
    (a : ℕ) (ha : 0 < a)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (a + 1) => true)) :
    (printedCopyStep palette resource a ha old).gadget.itemCount ≤
      old.gadget.itemCount +
        (resource.forkBoundary palette).gadget.itemCount := by
  unfold printedCopyStep
  rw [PaletteFormalBoundary.itemCount_relabelColour]
  have h := lastFirstPositiveNegativeJoin_itemCount_le ha palette
    (fun _ : Fin a => true) (fun _ : Fin 2 => true)
    (old.relabelColour (booleanTrueWord_snoc a))
    ((resource.forkBoundary palette).relabelColour
      booleanForkWord_eq_cons)
  simpa only [PaletteFormalBoundary.itemCount_relabelColour] using h

/-- Every intermediate physical spider has item count linear in its
copy degree, with a constant determined by the fixed three labels. -/
theorem printedCopySpider_itemCount_le (degree : ℕ) :
    (printedCopySpider palette resource degree).gadget.itemCount ≤
      printedCopySeedItemCount palette resource +
        degree * (resource.forkBoundary palette).gadget.itemCount := by
  induction degree using Nat.twoStepInduction with
  | zero =>
      simp only [printedCopySpider_zero, zero_mul, Nat.add_zero]
      exact le_max_left _ _
  | one =>
      simp only [printedCopySpider_one, one_mul]
      exact le_trans (le_max_right _ _)
        (Nat.le_add_right _ _)
  | more n _ ih =>
      rw [printedCopySpider_more]
      rw [PaletteFormalBoundary.castUniform,
        PaletteFormalBoundary.itemCount_relabelColour,
        PaletteFormalBoundary.itemCount_castPortCount]
      have hstep := printedCopyStep_itemCount_le palette resource
        (n + 1) (Nat.zero_lt_succ n)
        (printedCopySpider palette resource (n + 1))
      calc
        _ ≤ (printedCopySpider palette resource (n + 1)).gadget.itemCount +
            (resource.forkBoundary palette).gadget.itemCount := hstep
        _ ≤ printedCopySeedItemCount palette resource +
            (n + 1) * (resource.forkBoundary palette).gadget.itemCount +
            (resource.forkBoundary palette).gadget.itemCount := by omega
        _ = printedCopySeedItemCount palette resource +
            (n + 2) * (resource.forkBoundary palette).gadget.itemCount := by ring

/-- The complete printed-spider word, including fixed palette labels,
has a degree-nine polynomial bound in its degree. -/
theorem printedCopySpider_rawBacked_size_le
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (degree : ℕ) :
    (rawBackedBitEncoding signatureEncoding).size
      (printedCopySpider palette resource degree).gadget ≤
    booleanSpiderEncodingConstant palette signatureEncoding *
      (printedCopySeedItemCount palette resource +
        degree * (resource.forkBoundary palette).gadget.itemCount + 1) ^ 9 := by
  let diagram := printedCopySpider palette resource degree
  have hlabels : ∀ vertex : Fin diagram.gadget.shape.vertexCount,
      (signatureEncoding (diagram.gadget.shape.arity vertex)).size
        (diagram.gadget.signature vertex) ≤
          paletteSignatureEncodedBound palette signatureEncoding := by
    intro vertex
    exact diagram.cert.signature_encodedSize_le signatureEncoding vertex
  have hraw := rawBacked_size_le_monomial_of_bounded_labels
    signatureEncoding diagram.gadget
    (paletteSignatureEncodedBound palette signatureEncoding) hlabels
  have hitems := printedCopySpider_itemCount_le palette resource degree
  calc
    (rawBackedBitEncoding signatureEncoding).size diagram.gadget ≤
        booleanSpiderEncodingConstant palette signatureEncoding *
          (diagram.gadget.itemCount + 1) ^ 9 := by
      simpa only [booleanSpiderEncodingConstant] using hraw
    _ ≤ booleanSpiderEncodingConstant palette signatureEncoding *
          (printedCopySeedItemCount palette resource +
            degree * (resource.forkBoundary palette).gadget.itemCount + 1) ^ 9 := by
      gcongr

end SymPlGH.Bridge
