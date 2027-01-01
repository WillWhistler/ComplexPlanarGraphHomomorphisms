module

public import SymPlGH.Problem.Chronological.ChronologicalCutWordDirectory
public import SymPlGH.Problem.Swept.SweptNumberedCutMap

/-!
# Read the compact word directory of an actual swept subdivision

The paid cut writer advances the active arm of each wire.
The word directory reads the original wire name at every
job and binds the two freshly written directions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_whiteBigonMeasuredWordDirectory := natBitEncoding
abbrev Map_whiteBigonMeasuredWordDirectory := numericCheckerboardMapBits
abbrev Rows_whiteBigonMeasuredWordDirectory := listBitEncoding numericSweptWireContactRowBits
abbrev WhiteBigonMeasuredWordDirectory.Names := listBitEncoding N_whiteBigonMeasuredWordDirectory
open WhiteBigonMeasuredWordDirectory
abbrev Job_whiteBigonMeasuredWordDirectory := numericSweptWireContactJobBits
abbrev Contact_whiteBigonMeasuredWordDirectory := numericSweptContactBits
abbrev WhiteBigonMeasuredWordDirectory.Inputs := prodBitEncoding Map_whiteBigonMeasuredWordDirectory (prodBitEncoding Rows_whiteBigonMeasuredWordDirectory Names)

def originalWireRequestProgram : Program NumericSweptWireContactJob NumericSweptContact Job_whiteBigonMeasuredWordDirectory Contact_whiteBigonMeasuredWordDirectory :=
  ((projectSecond boolBitEncoding N_whiteBigonMeasuredWordDirectory).comp (projectFirst (prodBitEncoding boolBitEncoding N_whiteBigonMeasuredWordDirectory)
    (prodBitEncoding N_whiteBigonMeasuredWordDirectory N_whiteBigonMeasuredWordDirectory))).fanout (projectSecond (prodBitEncoding boolBitEncoding N_whiteBigonMeasuredWordDirectory) (prodBitEncoding N_whiteBigonMeasuredWordDirectory N_whiteBigonMeasuredWordDirectory))

/-- Every emitted job keeps the original forward flag, including
contacts whose active piece was allocated in the preceding job. -/
def measuredWireRequestsProgram :
    Program (List NumericSweptWireContactRow) (List NumericSweptContact) Rows_whiteBigonMeasuredWordDirectory (listBitEncoding Contact_whiteBigonMeasuredWordDirectory) :=
  (mapFramedList originalWireRequestProgram).comp numericSweptContactJobsProgram

/-- Use the forward/backward word writer on the same
measured jobs as the literal subdivided map. -/
def measuredWhiteBigonWordDirectoryProgram :
    Program (NumericCheckerboardMap × List NumericSweptWireContactRow × List ℕ) (List ℕ) Inputs Names :=
  let measured := projectSecond Map_whiteBigonMeasuredWordDirectory (prodBitEncoding Rows_whiteBigonMeasuredWordDirectory Names)
  let requests := measuredWireRequestsProgram.comp ((projectFirst Rows_whiteBigonMeasuredWordDirectory Names).comp measured)
  let words := (projectSecond Rows_whiteBigonMeasuredWordDirectory Names).comp measured
  whiteBigonSuccessorWordDirectoryProgram.comp
    ((projectFirst Map_whiteBigonMeasuredWordDirectory (prodBitEncoding Rows_whiteBigonMeasuredWordDirectory Names)).fanout (requests.fanout words))

/-- Running `measuredWhiteBigonWordDirectoryProgram` on `(m,rows,words)` returns
    `whiteBigonSuccessorWordDirectoryProgram.run (m,measuredWireRequestsProgram.run rows,words)`. -/
@[simp] theorem measuredWhiteBigonWordDirectoryProgram_run (m : NumericCheckerboardMap)
    (rows : List NumericSweptWireContactRow) (words : List ℕ) :
    measuredWhiteBigonWordDirectoryProgram.run (m,rows,words) =
      whiteBigonSuccessorWordDirectoryProgram.run (m,measuredWireRequestsProgram.run rows,words) := rfl

abbrev CutColumns := prodBitEncoding (listBitEncoding numericSweptIssuedContactBits) Map_whiteBigonMeasuredWordDirectory

/-- Produce the paid map and word addresses from one original
grouped contact input. -/
def measuredWhiteBigonCutAndWordsProgram :
    Program (NumericCheckerboardMap × List NumericSweptWireContactRow × List ℕ) (NumericSweptContactOutput × List ℕ)
      Inputs (prodBitEncoding CutColumns Names) :=
  let left := projectFirst Map_whiteBigonMeasuredWordDirectory (prodBitEncoding Rows_whiteBigonMeasuredWordDirectory Names)
  let rows := (projectFirst Rows_whiteBigonMeasuredWordDirectory Names).comp (projectSecond Map_whiteBigonMeasuredWordDirectory (prodBitEncoding Rows_whiteBigonMeasuredWordDirectory Names))
  (numericSweptContactProgram.comp (left.fanout rows)).fanout measuredWhiteBigonWordDirectoryProgram

/-- Running `measuredWhiteBigonCutAndWordsProgram` on `(m,rows,words)` returns
    `(numericSweptContactProgram.run (m,rows),measuredWhiteBigonWordDirectoryProgram.run
    (m,rows,words))`. -/
@[simp] theorem measuredWhiteBigonCutAndWordsProgram_run (m : NumericCheckerboardMap)
    (rows : List NumericSweptWireContactRow) (words : List ℕ) :
    measuredWhiteBigonCutAndWordsProgram.run (m,rows,words) =
      (numericSweptContactProgram.run (m,rows),measuredWhiteBigonWordDirectoryProgram.run (m,rows,words)) := rfl

end SymPlGH.Record

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH.Record SymPlGH.Source SymPlGH.Source.MapCode Set Kasteleyn

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (edges : Fin (Fintype.card E) ≃ E) (gateNumber : B ↪ ℕ)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
