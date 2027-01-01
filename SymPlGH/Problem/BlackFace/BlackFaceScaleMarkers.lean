module

public import SymPlGH.Problem.BlackFace.BlackFaceStitchCounts
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Physical marker words for checkerboard scale powers

The numbered contour writer pays one token per original
edge, signed edge, product and counit. Removing the first entry
of each nonempty contour gives exactly its product positions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured
open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped BigOperators Classical

abbrev N_blackFaceScaleMarkers := natBitEncoding
abbrev Row_blackFaceScaleMarkers := listBitEncoding N_blackFaceScaleMarkers
abbrev Rows_blackFaceScaleMarkers := listBitEncoding Row_blackFaceScaleMarkers
abbrev BlackFaceScaleMarkers.SiteRows := listBitEncoding (listBitEncoding exteriorSiteFlagBits)
open BlackFaceScaleMarkers
abbrev BlackFaceScaleMarkers.Contours := prodBitEncoding Row_blackFaceScaleMarkers Rows_blackFaceScaleMarkers
abbrev U_blackFaceScaleMarkers := listBitEncoding unitBitEncoding

attribute [local irreducible] MapCode.orbitPortList otherBlackFaceRoots

/-- The edge, signed-edge, product and counit marker words, respectively. -/
abbrev CheckerboardScaleMarkers := (List Unit × List Unit) × (List Unit × List Unit)

/-- The bit encoding of `CheckerboardScaleMarkers`. -/
abbrev checkerboardScaleMarkerBits : BitEncoding CheckerboardScaleMarkers :=
  prodBitEncoding (prodBitEncoding U_blackFaceScaleMarkers U_blackFaceScaleMarkers) (prodBitEncoding U_blackFaceScaleMarkers U_blackFaceScaleMarkers)

def numberedScaleMarkers : Program ExteriorNumberedData CheckerboardScaleMarkers
    exteriorNumberedDataBits checkerboardScaleMarkerBits := by
  let contour := (projectSecond SiteRows Contours).comp (projectSecond Row_blackFaceScaleMarkers (prodBitEncoding SiteRows Contours))
  let chosen := (projectFirst Row_blackFaceScaleMarkers Rows_blackFaceScaleMarkers).comp contour
  let others := (projectSecond Row_blackFaceScaleMarkers Rows_blackFaceScaleMarkers).comp contour
  let all := (appendFramedList Row_blackFaceScaleMarkers).comp (((singletonFramedList Row_blackFaceScaleMarkers).comp chosen).fanout others)
  let mark := mapFramedList (constant N_blackFaceScaleMarkers unitBitEncoding ())
  let edge := mark.comp ((flattenFramedList N_blackFaceScaleMarkers).comp all)
  let signed := mark.comp (projectFirst Row_blackFaceScaleMarkers (prodBitEncoding SiteRows Contours))
  let product := mark.comp ((flattenFramedList N_blackFaceScaleMarkers).comp ((mapFramedList (dropFirstFramedList N_blackFaceScaleMarkers)).comp all))
  let counit := (mapFramedList (constant Row_blackFaceScaleMarkers unitBitEncoding ())).comp all
  exact (edge.fanout signed).fanout (product.fanout counit)

/-- Print the scale markers from the actual fielded graph and selected dart. -/
def fieldedCheckerboardScaleMarkers {l r : ℕ} (P : Presentation l r) :
    Program (FieldedInput P × ℕ) CheckerboardScaleMarkers
      (prodBitEncoding (fieldedInputBits P) N_blackFaceScaleMarkers) checkerboardScaleMarkerBits :=
  let ordinary := SymPlGH.GHStatement.publicInputBits.toFinEncoding
  let graph := (Program.ofPolytime publicInputBits ordinary PlaneInput.toOrdinaryInput
    PlaneInput.toOrdinaryBitized_polytime).comp (fieldedGraphProgram P)
  numberedScaleMarkers.comp (publicExteriorNumberedDataProgram.comp
    ((graph.comp (projectFirst (fieldedInputBits P) N_blackFaceScaleMarkers)).fanout (projectSecond (fieldedInputBits P) N_blackFaceScaleMarkers)))

end SymPlGH.Record
