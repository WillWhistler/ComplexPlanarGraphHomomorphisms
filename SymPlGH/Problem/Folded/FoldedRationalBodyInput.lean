module

public import SymPlGH.Problem.Rational.RationalRimBodyGrafts
public import SymPlGH.Problem.Folded.FoldedInteriorVacuumRoster

/-!
# Read the folded interior directly from the numbered body scan

The same rational window provides the actual incidence,
original root contour and computed graft edits. Those three
rows feed the native vacuum directory at the original sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarHom.Complexity PairProjectionMachines

abbrev N_foldedRationalBodyInput := PlanarHom.Complexity.BitEncoding.nat
abbrev B_foldedRationalBodyInput := PlanarHom.Complexity.BitEncoding.bool
abbrev Marks_foldedRationalBodyInput := (B_foldedRationalBodyInput.prod (N_foldedRationalBodyInput.prod N_foldedRationalBodyInput)).list
abbrev Edit_foldedRationalBodyInput := N_foldedRationalBodyInput.prod (N_foldedRationalBodyInput.prod N_foldedRationalBodyInput.list)
private abbrev GraftResult := N_foldedRationalBodyInput.list.prod Edit_foldedRationalBodyInput.list
private abbrev Data := Marks_foldedRationalBodyInput.prod GraftResult
abbrev FoldedFoldedRationalBodyInput.Source := rationalBodyGraftInputEncoding
open FoldedFoldedRationalBodyInput
private abbrev Marked := markedBodyIncidenceCode.toFinEncoding
abbrev MarkedSource := markedBodyGraftInputEncoding
abbrev Context_foldedRationalBodyInput := PlanarHom.Complexity.BitEncoding.ofLocal MarkedSource
abbrev Rows_foldedRationalBodyInput := N_foldedRationalBodyInput.list.list
private abbrev Root := N_foldedRationalBodyInput.prod N_foldedRationalBodyInput
abbrev RootLocal := prodBitEncoding natBitEncoding natBitEncoding

abbrev foldedBodyData (a : MarkedBodyGraftInput) : NumberedBodyGraftSitesInput :=
  (a.1.2,numberedBodyStartRow a.2,(markedBodyGraftsProgram.run a).2)

theorem fp_foldedBodyMarks :
    FP Context_foldedRationalBodyInput Marks_foldedRationalBodyInput (fun a : MarkedBodyGraftInput => a.1.2) := by
  let marked := projectFirst Marked (prodBitEncoding Rows_foldedRationalBodyInput.toFinEncoding RootLocal)
  have printed : FP Context_foldedRationalBodyInput markedBodyIncidenceCode marked.run :=
    (FP.ofLocalProgram marked).transportOutput (fun _ => rfl)
  exact (printed.comp (fp_snd PlanarHom.Complexity.BitEncoding.unaryNat Marks_foldedRationalBodyInput)).congr (fun _ => rfl)

theorem fp_foldedBodyStart :
    FP Context_foldedRationalBodyInput N_foldedRationalBodyInput.list (fun a : MarkedBodyGraftInput => numberedBodyStartRow a.2) := by
  let context := projectSecond Marked (prodBitEncoding Rows_foldedRationalBodyInput.toFinEncoding RootLocal)
  let rows := (projectFirst Rows_foldedRationalBodyInput.toFinEncoding RootLocal).comp context
  let root := (projectSecond Rows_foldedRationalBodyInput.toFinEncoding RootLocal).comp context
  let address := (projectFirst natBitEncoding natBitEncoding).comp root
  let anchor := (projectSecond natBitEncoding natBitEncoding).comp root
  have rowsFP : FP Context_foldedRationalBodyInput Rows_foldedRationalBodyInput rows.run := (FP.ofLocalProgram rows).transportOutput (fun _ => rfl)
  have addressFP : FP Context_foldedRationalBodyInput N_foldedRationalBodyInput address.run := (FP.ofLocalProgram address).transportOutput (fun _ => rfl)
  have anchorFP : FP Context_foldedRationalBodyInput N_foldedRationalBodyInput anchor.run := (FP.ofLocalProgram anchor).transportOutput (fun _ => rfl)
  exact ((rowsFP.pair (addressFP.pair anchorFP)).comp fp_numberedBodyStartRow).congr (fun _ => rfl)

theorem fp_foldedBodyEdits :
    FP Context_foldedRationalBodyInput Edit_foldedRationalBodyInput.list (fun a : MarkedBodyGraftInput => (markedBodyGraftsProgram.run a).2) := by
  have grafts : FP Context_foldedRationalBodyInput GraftResult markedBodyGraftsProgram.run :=
    (FP.ofLocalProgram markedBodyGraftsProgram).transportOutput (fun _ => rfl)
  exact (grafts.comp (fp_snd N_foldedRationalBodyInput.list Edit_foldedRationalBodyInput.list)).congr (fun _ => rfl)

/-- Use the original marks, root rotation and exact compiled grafts
to read the body sites. -/
def foldedMarkedBodyDataProgram :
    Program MarkedBodyGraftInput NumberedBodyGraftSitesInput MarkedSource numberedBodyGraftSitesBits :=
  Program.ofPolytime MarkedSource numberedBodyGraftSitesBits foldedBodyData
    (fp_foldedBodyMarks.pair (fp_foldedBodyStart.pair fp_foldedBodyEdits))

/-- Read body sites from the classified rational window. -/
def foldedRationalBodyDataProgram :
    Program RationalBodyGraftInput NumberedBodyGraftSitesInput Source numberedBodyGraftSitesBits :=
  foldedMarkedBodyDataProgram.comp markRationalBodyGraftInputProgram

abbrev FoldedFoldedRationalBodyInput.Directory := listBitEncoding foldedOwnerVacuumRowBits

/-- A rational body input with folded owners. -/
abbrev FoldedRationalBodyInput := RationalBodyGraftInput × List FoldedOwnerVacuumRow

/-- The bit encoding of `FoldedRationalBodyInput`, as pairs of `Source` and `Directory`. -/
abbrev foldedRationalBodyInputBits : SymPlGH.BitEncoding FoldedRationalBodyInput :=
  prodBitEncoding Source Directory

/-- Use the original addressed root's own vacuum row and its
retained source directory with the computed graft history. -/
def foldedRationalInteriorInputProgram :
    Program FoldedRationalBodyInput FoldedInteriorVacuumInput foldedRationalBodyInputBits
        foldedInteriorVacuumInputBits := by
  let measured := projectFirst Source Directory
  let directory := projectSecond Source Directory
  let root := (projectFirst natBitEncoding natBitEncoding).comp
    ((projectSecond Rows_foldedRationalBodyInput.toFinEncoding RootLocal).comp
      ((projectSecond rationalRimBodyInputEncoding (prodBitEncoding Rows_foldedRationalBodyInput.toFinEncoding RootLocal)).comp measured))
  exact (((foldedRationalBodyDataProgram.comp measured).fanout root).fanout directory)

end SymPlGH.Record
