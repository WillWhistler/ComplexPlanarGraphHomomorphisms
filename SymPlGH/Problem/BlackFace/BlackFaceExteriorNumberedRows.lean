module

public import SymPlGH.Problem.BlackFace.BlackFaceSiteFlagProgram
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorRawWriter

/-!
# The paired and ordered rows of the checkerboard exterior

The wire roster prices both arms of each signed edge and one
leaf per black dart. The selected contour supplies the boundary
in its literal original order. Other contours each give an
unopened trace coupon with the original cyclic rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Complexity.Structured

abbrev BlackFaceExteriorNumberedRows.N := natBitEncoding
open BlackFaceExteriorNumberedRows
abbrev Row_blackFaceExteriorNumberedRows := listBitEncoding N
abbrev Rows_blackFaceExteriorNumberedRows := listBitEncoding Row_blackFaceExteriorNumberedRows
abbrev BlackFaceExteriorNumberedRows.SiteRows := listBitEncoding (listBitEncoding exteriorSiteFlagBits)
abbrev BlackFaceExteriorNumberedRows.Contours := prodBitEncoding Row_blackFaceExteriorNumberedRows Rows_blackFaceExteriorNumberedRows
abbrev BlackFaceExteriorNumberedRows.Placement := prodBitEncoding SiteRows Contours

/-- The signed roster, local site flags, selected contour, and
other black contours with their original dart numbers. -/
abbrev ExteriorNumberedData :=
  List ℕ × (List (List ExteriorSiteFlag) × (List ℕ × List (List ℕ)))
/-- The bit encoding of pairs of `Row` and `Placement`. -/
abbrev exteriorNumberedDataBits := prodBitEncoding Row_blackFaceExteriorNumberedRows Placement

def enumerateAddresses : Program (List ℕ) (List ℕ) Row_blackFaceExteriorNumberedRows Row_blackFaceExteriorNumberedRows :=
  (mapFramedList (projectFirst N N)).comp (enumerateFramedList N)

@[simp] theorem enumerateAddresses_run (row : List ℕ) :
    enumerateAddresses.run row = List.range row.length := by
  simp [enumerateAddresses,List.mapIdx_eq_ofFn,List.ofFn_eq_map,Function.comp_def,List.map_coe_finRange_eq_range]

def BlackFaceExteriorNumberedRows.double : Program ℕ ℕ N N :=
  add.comp ((Program.identity N).fanout (Program.identity N))

@[simp] theorem BlackFaceExteriorNumberedRows.double_run (n : ℕ) : double.run n = 2*n := by
  simp [double,Nat.two_mul]

def twoMates : Program ℕ (List ℕ) N Row_blackFaceExteriorNumberedRows :=
  listFixedPrograms N N [twoMulAddOne, double]

def pairedRows : Program ExteriorNumberedData (List ℕ) exteriorNumberedDataBits Row_blackFaceExteriorNumberedRows := by
  let signed := projectFirst Row_blackFaceExteriorNumberedRows Placement
  let faces := (projectSecond SiteRows Contours).comp (projectSecond Row_blackFaceExteriorNumberedRows Placement)
  let chosen := (projectFirst Row_blackFaceExteriorNumberedRows Rows_blackFaceExteriorNumberedRows).comp faces
  let other := (flattenFramedList N).comp ((projectSecond Row_blackFaceExteriorNumberedRows Rows_blackFaceExteriorNumberedRows).comp faces)
  let append (f g : Program ExteriorNumberedData (List ℕ) exteriorNumberedDataBits Row_blackFaceExteriorNumberedRows) :=
    (appendFramedList N).comp (f.fanout g)
  let wires := append (append signed signed) (append chosen other)
  exact (flattenFramedList N).comp ((mapFramedList twoMates).comp (enumerateAddresses.comp wires))

def signedCouponFlags : Program (ℕ × ℕ) (List ℕ) (prodBitEncoding N N) Row_blackFaceExteriorNumberedRows := by
  let count := projectFirst N N
  let rank := projectSecond N N
  exact listFixedPrograms (prodBitEncoding N N) N
    [twoMulAddOne.comp rank,twoMulAddOne.comp (add.comp (count.fanout rank))]

def signedRows : Program (List ℕ) (List (List ℕ)) Row_blackFaceExteriorNumberedRows Rows_blackFaceExteriorNumberedRows :=
  (retainedWordRow signedCouponFlags).comp ((lengthFramedList N).fanout enumerateAddresses)

def leafMate (negative : ℕ) (dart : ℕ) : ℕ :=
  2*(2*negative+dart/2)+1

def leafMateProgram : Program (ℕ × ℕ) ℕ (prodBitEncoding N N) N :=
  twoMulAddOne.comp (add.comp ((double.comp (projectFirst N N)).fanout (divTwo.comp (projectSecond N N))))

private theorem leafMateProgram_run (negative dart : ℕ) :
    leafMateProgram.run (negative,dart) = leafMate negative dart := by
  simp only [leafMateProgram,leafMate,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    double_run,add_run,divTwo_run,twoMulAddOne_run]

def exteriorPortsAndBoundary : Program ExteriorNumberedData (List (List ℕ) × List ℕ)
    exteriorNumberedDataBits (prodBitEncoding Rows_blackFaceExteriorNumberedRows Row_blackFaceExteriorNumberedRows) := by
  let signed := projectFirst Row_blackFaceExteriorNumberedRows Placement
  let places := projectSecond Row_blackFaceExteriorNumberedRows Placement
  let sites := (mapFramedList (mapFramedList (projectFirst N (prodBitEncoding boolBitEncoding N)))).comp
    ((projectFirst SiteRows Contours).comp places)
  let contours := (projectSecond SiteRows Contours).comp places
  let count := (lengthFramedList N).comp signed
  let closed := (retainedWordRow (retainedWordRow leafMateProgram)).comp
    (count.fanout ((projectSecond Row_blackFaceExteriorNumberedRows Rows_blackFaceExteriorNumberedRows).comp contours))
  let exposed := (retainedWordRow leafMateProgram).comp
    (count.fanout ((projectFirst Row_blackFaceExteriorNumberedRows Rows_blackFaceExteriorNumberedRows).comp contours))
  let coupons := (appendFramedList Row_blackFaceExteriorNumberedRows).comp ((signedRows.comp signed).fanout closed)
  exact ((appendFramedList Row_blackFaceExteriorNumberedRows).comp (sites.fanout coupons)).fanout exposed

/-- Assemble the two ends of every wire, the ordered site and
coupon rows, and the selected exposed flags. -/
def checkerboardExteriorNumberedRowsProgram :
    Program ExteriorNumberedData ExteriorRawRows exteriorNumberedDataBits exteriorRawRowsBits :=
  pairedRows.fanout exteriorPortsAndBoundary

/-- The exterior rows program computes the paired and ordered rows of the checkerboard exterior. -/
theorem checkerboardExteriorNumberedRowsProgram_exact
    (negative : List ℕ) (sites : List (List ExteriorSiteFlag))
    (chosen : List ℕ) (other : List (List ℕ)) :
    checkerboardExteriorNumberedRowsProgram.run (negative,(sites,(chosen,other))) =
      ((List.range (2*negative.length+chosen.length+other.flatten.length)).flatMap
          (fun i => [2*i+1,2*i]),
        (sites.map (List.map Prod.fst) ++
            ((List.range negative.length).map (fun r => [2*r+1,2*(negative.length+r)+1]) ++
              other.map (List.map (leafMate negative.length))),
          chosen.map (leafMate negative.length))) := by
  rw [checkerboardExteriorNumberedRowsProgram,Program.fanout_run]
  apply Prod.ext
  · have mate (i : ℕ) : twoMates.run i = [2*i+1,2*i] := by
      simp [twoMates]
    simp only [pairedRows,Program.comp_run,Program.fanout_run,appendFramedList_run,projectFirst_run,
      projectSecond_run,flattenFramedList_run,enumerateAddresses_run,mapFramedList_run,List.length_append,
      List.flatMap_def]
    have count : negative.length+negative.length+(chosen.length+other.flatten.length) =
        2*negative.length+chosen.length+other.flatten.length := by omega
    rw [count]
    exact congrArg List.flatten (List.map_congr_left fun i _ => mate i)
  · have rows : (mapFramedList (projectFirst N (prodBitEncoding boolBitEncoding N))).run =
          List.map (Prod.fst : ExteriorSiteFlag → ℕ) := by funext _; rfl
    have signed (r : ℕ) :
        signedCouponFlags.run (negative.length,r) = [2*r+1,2*(negative.length+r)+1] := by
      simp [signedCouponFlags]
    have leaf (row : List ℕ) :
        (retainedWordRow leafMateProgram).run (negative.length,row) =
          row.map (leafMate negative.length) := by
      simp only [retainedWordRow_run,leafMateProgram_run]
    simp only [exteriorPortsAndBoundary,Program.comp_run,Program.fanout_run,appendFramedList_run,
      projectFirst_run,projectSecond_run,mapFramedList_run,rows,signedRows,retainedWordRow_run,leaf,
      lengthFramedList_run,enumerateAddresses_run,signed]

/-- Assemble and encode the raw shape from the emitted literal
site, signed-edge, face and boundary rows. -/
def checkerboardExteriorRawWriter :
    Program ExteriorNumberedData RawShapeCode exteriorNumberedDataBits RawShapeCode.bitEncoding :=
  exteriorRawShapeProgram.comp checkerboardExteriorNumberedRowsProgram

end SymPlGH.Record
