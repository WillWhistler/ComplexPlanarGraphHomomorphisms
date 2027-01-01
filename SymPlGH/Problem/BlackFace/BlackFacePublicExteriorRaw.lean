module

public import SymPlGH.Problem.BlackFace.BlackFacePublicExteriorSites
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorContours
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorNumberedRows
public import SymPlGH.Problem.BlackFace.BlackFacePublicOriginProgram

/-!
# Compile the raw exterior and its original boundary addresses

The actual public multigraph determines the complete internal site
rotations, signed edge occurrences and black face contours. One
selected face is exposed in its original order. Its origin row
retains the exact public dart and the word stored at that address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Diagram SymPlGH.Complexity.Structured
open PlanarCounting.Statement

abbrev N_blackFacePublicExteriorRaw := natBitEncoding
abbrev Row_blackFacePublicExteriorRaw := listBitEncoding N_blackFacePublicExteriorRaw
abbrev Rows_blackFacePublicExteriorRaw := listBitEncoding Row_blackFacePublicExteriorRaw
private abbrev Word := bitstringEncoding
private abbrev Words := listBitEncoding Word
abbrev BlackFacePublicExteriorRaw.Ordinary := SymPlGH.GHStatement.publicInputBits.toFinEncoding
open BlackFacePublicExteriorRaw
abbrev Seeded := prodBitEncoding Ordinary N_blackFacePublicExteriorRaw
abbrev BlackFacePublicExteriorRaw.Contours := prodBitEncoding Row_blackFacePublicExteriorRaw Rows_blackFacePublicExteriorRaw

/-- Expose the selected original face in the actual rotation
computed from the public graph code. -/
def publicExteriorContoursProgram :
    Program (PlaneGraphInput × ℕ) (List ℕ × List (List ℕ)) Seeded Contours :=
  numberedExteriorContoursProgram.comp
    ((publicExteriorMapTablesProgram.comp (projectFirst Ordinary N_blackFacePublicExteriorRaw)).fanout (projectSecond Ordinary N_blackFacePublicExteriorRaw))

/-- The exterior contours program computes the contours of the public exterior. -/
theorem publicExteriorContoursProgram_exact (input : PlaneGraphInput)
    (well : (publicBoundaryDiscMap input).WellFormed)
    (start : Fin (publicBoundaryDiscMap input).dartCount) :
    let map := publicBoundaryDiscMap input
    publicExteriorContoursProgram.run (input,start.val) =
      ((MapCode.orbitPortList (map.facePermutation well) start).map Fin.val,
        (otherBlackFaceRoots map well start).map
          (fun root => (MapCode.orbitPortList (map.facePermutation well) root).map Fin.val)) := by
  intro map
  have run : publicExteriorContoursProgram.run (input,start.val) =
      numberedExteriorContoursProgram.run (publicExteriorMapTablesProgram.run input,start.val) := rfl
  rw [run,publicExteriorMapTablesProgram_exact]
  exact numberedExteriorContoursProgram_exact map well start

/-- Every input row of the raw shape is paid by the original
public diagram and the selected physical dart number. -/
def publicExteriorNumberedDataProgram :
    Program (PlaneGraphInput × ℕ) ExteriorNumberedData Seeded exteriorNumberedDataBits :=
  let original := projectFirst Ordinary N_blackFacePublicExteriorRaw
  let signed := numberedCheckerboardNegativeRosterProgram.comp (publicExteriorMapTablesProgram.comp original)
  let sites := publicExteriorSiteRowsProgram.comp original
  signed.fanout (sites.fanout publicExteriorContoursProgram)

/-- Total standard bit-program for the exterior's physical raw
shape at a specified original face. -/
def publicExteriorRawShapeProgram :
    Program (PlaneGraphInput × ℕ) RawShapeCode Seeded RawShapeCode.bitEncoding :=
  checkerboardExteriorRawWriter.comp publicExteriorNumberedDataProgram

/-- The exterior shape program computes the raw shape of the public exterior. -/
theorem publicExteriorRawShapeProgram_exact (input : PlaneGraphInput) (start : ℕ) :
    publicExteriorRawShapeProgram.run (input,start) =
      exteriorRawShape (checkerboardExteriorNumberedRowsProgram.run
        (publicExteriorNumberedDataProgram.run (input,start))) := rfl

private abbrev WordInput := prodBitEncoding Words N_blackFacePublicExteriorRaw

private abbrev Request := prodBitEncoding Seeded Words
private abbrev Origins := listBitEncoding faceOccurrenceOriginBits

end SymPlGH.Record
