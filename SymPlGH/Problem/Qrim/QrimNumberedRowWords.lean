module

public import SymPlGH.Problem.Qrim.QrimNumberedRows
public import PlanarHom.LocalListRecode

/-!
# Run the original contour on all measured row components

Every contour uses the original edge positions and the same rotation
table. The component predicate changes only the Boolean entry of
the numbered marked row; original edge and site names stay intact.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH
open SymPlGH.Complexity.Structured
open scoped Classical

abbrev QrimNumberedRowWords.PN := PlanarHom.Complexity.BitEncoding.nat
open QrimNumberedRowWords
abbrev QrimNumberedRowWords.PB := PlanarHom.Complexity.BitEncoding.bool
abbrev QrimNumberedRowWords.PM := PB.prod (PN.prod PN)
abbrev N_qrimNumberedRowWords := natBitEncoding
abbrev B_qrimNumberedRowWords := boolBitEncoding
abbrev Part_qrimNumberedRowWords := PN.list.toFinEncoding
abbrev QrimNumberedRowWords.Rotations := PN.list.list.toFinEncoding
abbrev QrimNumberedRowWords.Word := PN.list.toFinEncoding
abbrev PEdits := (PN.prod (PN.prod PN.list)).list
abbrev QrimNumberedRowWords.Old := listBitEncoding bodyEdgeMarkBits
abbrev QrimNumberedRowWords.Sides := listBitEncoding B_qrimNumberedRowWords
abbrev Ends_qrimNumberedRowWords := prodBitEncoding N_qrimNumberedRowWords N_qrimNumberedRowWords

abbrev QrimRowsInput := (MarkedBodyIncidence × List Bool) × List (List ℕ)

abbrev qrimRowsInputBits : SymPlGH.BitEncoding QrimRowsInput :=
  prodBitEncoding qrimNumberedRowInputBits.toFinEncoding Rotations

abbrev qrimIssuedContactRowBits : SymPlGH.BitEncoding (ℕ × List QrimContact) :=
  prodBitEncoding N_qrimNumberedRowWords (listBitEncoding qrimContactBits)

def numberedQrimPartMarks (marked : List BodyEdgeMark) (part : List ℕ) :
    List BodyEdgeMark :=
  marked.map (fun e => (e.1 && decide (e.2.1 ∈ part),e.2))

def qrimPartMarkProgram :
    Program (List ℕ × BodyEdgeMark) BodyEdgeMark (prodBitEncoding Part_qrimNumberedRowWords bodyEdgeMarkBits)
      bodyEdgeMarkBits := by
  let part := projectFirst Part_qrimNumberedRowWords bodyEdgeMarkBits
  let e := projectSecond Part_qrimNumberedRowWords bodyEdgeMarkBits
  let old := (projectFirst B_qrimNumberedRowWords Ends_qrimNumberedRowWords).comp e
  let ends := (projectSecond B_qrimNumberedRowWords Ends_qrimNumberedRowWords).comp e
  let source := (projectFirst N_qrimNumberedRowWords N_qrimNumberedRowWords).comp ends
  let names := (FP.ofLocalProgram source).transportOutput (ec := PN) (fun _ => rfl)
  let roster := (FP.ofLocalProgram part).transportOutput (ec := PN.list) (fun _ => rfl)
  let here := ((names.pair roster).comp GraphComponentMachines.fp_mem).toLocalProgram B_qrimNumberedRowWords (fun _ => rfl)
  exact ((ofFiniteDomain (prodBitEncoding B_qrimNumberedRowWords B_qrimNumberedRowWords) B_qrimNumberedRowWords (fun (x,y) => x && y)).comp (old.fanout here)).fanout ends

private theorem qrimPartMarkProgram_run (part : List ℕ) (e : BodyEdgeMark) :
    qrimPartMarkProgram.run (part,e) = (e.1 && decide (e.2.1 ∈ part),e.2) := by
  rfl

def numberedQrimRowContourInput (input : QrimRowsInput) (part : List ℕ) : QrimContourInput :=
  ((numberedQrimPartMarks input.1.1.2 part,part.headD 0),input.2,input.2.getD (part.headD 0) [])

def localQrimEdgeMarkProgram : Program BodyEdgeMark BodyEdgeMark PM.toFinEncoding bodyEdgeMarkBits :=
  let flag := (fp_fst PB (PN.prod PN)).toLocalProgram B_qrimNumberedRowWords (fun _ => rfl)
  let ends := fp_snd PB (PN.prod PN)
  let source := (ends.comp (fp_fst PN PN)).toLocalProgram N_qrimNumberedRowWords (fun _ => rfl)
  let target := (ends.comp (fp_snd PN PN)).toLocalProgram N_qrimNumberedRowWords (fun _ => rfl)
  flag.fanout (source.fanout target)

@[simp] theorem localQrimEdgeMarkProgram_run (e : BodyEdgeMark) :
    localQrimEdgeMarkProgram.run e = e := rfl

abbrev QrimNumberedRowWords.Source := qrimNumberedRowInputBits.toFinEncoding
abbrev QrimNumberedRowWords.LocalRows := prodBitEncoding Old Sides
abbrev QrimNumberedRowWords.Tree := prodBitEncoding Old N_qrimNumberedRowWords

def qrimOriginalRowsProgram :
    Program (MarkedBodyIncidence × List Bool) (List BodyEdgeMark × List Bool) Source LocalRows := by
  let rawSides := fp_snd markedBodyIncidenceCode PB.list
  let sideWords := (PlanarHom.LocalListRecode.localProgram PB).comp
    (rawSides.toLocalProgram PB.list.toFinEncoding (fun _ => rfl))
  let sides := (mapFramedList ((fp_id PB).toLocalProgram B_qrimNumberedRowWords (fun _ => rfl))).comp sideWords
  let marks := fp_fst markedBodyIncidenceCode PB.list
  let rawEdges := marks.comp (fp_snd PlanarHom.Complexity.BitEncoding.unaryNat PM.list)
  let edgeWords := (PlanarHom.LocalListRecode.localProgram PM).comp
    (rawEdges.toLocalProgram PM.list.toFinEncoding (fun _ => rfl))
  exact ((mapFramedList localQrimEdgeMarkProgram).comp edgeWords).fanout sides

private theorem qrimOriginalRowsProgram_run (input : MarkedBodyIncidence × List Bool) :
    qrimOriginalRowsProgram.run input = (input.1.2,input.2) := by
  change (input.1.2.map localQrimEdgeMarkProgram.run,input.2.map id) = _
  simp only [List.map_id,show localQrimEdgeMarkProgram.run = id from funext localQrimEdgeMarkProgram_run]

def qrimContourInputProgram :
    Program ((List BodyEdgeMark × ℕ) × List (List ℕ)) QrimContourInput
      (prodBitEncoding Tree Rotations) qrimContourInputBits := by
  let tree := projectFirst Tree Rotations
  let rotations := projectSecond Tree Rotations
  let root := (projectSecond Old N_qrimNumberedRowWords).comp tree
  let rots := (FP.ofLocalProgram rotations).transportOutput (ec := PN.list.list) (fun _ => rfl)
  let rootFP := (FP.ofLocalProgram root).transportOutput (ec := PN) (fun _ => rfl)
  let empty := fp_const (PlanarHom.Complexity.BitEncoding.ofLocal (prodBitEncoding Tree Rotations)) PN.list []
  let start := (rots.pair (rootFP.pair empty)).comp (DynamicListIndexMachines.fp_getDWithDefault PN.list [])
  exact ((FP.ofLocalProgram tree).pair (rots.pair start)).toLocalProgram qrimContourInputBits (fun _ => rfl)

private theorem qrimContourInputProgram_run (tree : List BodyEdgeMark × ℕ) (rows : List (List ℕ)) :
    qrimContourInputProgram.run (tree,rows) = (tree,rows,rows.getD tree.2 []) := rfl

def qrimContourDigitsProgram :
    Program QrimContourInput (List ℕ) qrimContourInputBits (listBitEncoding N_qrimNumberedRowWords) := by
  let counted := (FP.ofLocalProgram numberedQrimContourProgram).transportOutput
    (ec := PN.list.prod PEdits) (fun _ => rfl)
  let contourWords := (PlanarHom.LocalListRecode.localProgram PN).comp
    ((counted.comp (fp_fst PN.list PEdits)).toLocalProgram Word (fun _ => rfl))
  exact (mapFramedList ((fp_id PN).toLocalProgram N_qrimNumberedRowWords (fun _ => rfl))).comp contourWords

attribute [local irreducible] numberedQrimContourProgram in
private theorem qrimContourDigitsProgram_run (input : QrimContourInput) :
    qrimContourDigitsProgram.run input = (numberedQrimContourProgram.run input).1 := by
  change ((numberedQrimContourProgram.run input).1).map id = _
  exact List.map_id _

/-- Print the contour read for one actual numeric component part. -/
def numberedQrimOneContactRowProgram :
    Program (QrimRowsInput × List ℕ) (ℕ × List QrimContact)
      (prodBitEncoding qrimRowsInputBits Part_qrimNumberedRowWords) qrimIssuedContactRowBits := by
  let raw := projectFirst qrimRowsInputBits Part_qrimNumberedRowWords
  let part := projectSecond qrimRowsInputBits Part_qrimNumberedRowWords
  let root := (ListDecompositionMachines.fp_headD PN 0 |>.toLocalProgram N_qrimNumberedRowWords (fun _ => rfl)).comp part
  let original := qrimOriginalRowsProgram.comp ((projectFirst Source Rotations).comp raw)
  let old := (projectFirst Old Sides).comp original
  let sides := (projectSecond Old Sides).comp original
  let selected := (retainedWordRow qrimPartMarkProgram).comp (part.fanout old)
  let rotations := (projectSecond Source Rotations).comp raw
  let job := qrimContourInputProgram.comp ((selected.fanout root).fanout rotations)
  let contour := qrimContourDigitsProgram.comp job
  let contacts := numberedQrimContactsProgram.comp ((selected.fanout sides).fanout contour)
  exact root.fanout contacts

attribute [local irreducible] qrimOriginalRowsProgram qrimContourInputProgram qrimContourDigitsProgram
  numberedQrimContactsProgram numberedQrimContourProgram in
theorem numberedQrimOneContactRowProgram_run (input : QrimRowsInput) (part : List ℕ) :
    numberedQrimOneContactRowProgram.run (input,part) =
      let job := numberedQrimRowContourInput input part
      (part.headD 0,numberedQrimContactsProgram.run
        ((job.1.1,input.1.2),(numberedQrimContourProgram.run job).1)) := by
  have root : (ListDecompositionMachines.fp_headD PN 0 |>.toLocalProgram N_qrimNumberedRowWords (fun _ => rfl)).run part =
      part.headD 0 := rfl
  simp only [numberedQrimOneContactRowProgram,numberedQrimRowContourInput,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,root,qrimOriginalRowsProgram_run,retainedWordRow_run,
    qrimPartMarkProgram_run,qrimContourInputProgram_run,qrimContourDigitsProgram_run,numberedQrimPartMarks]

/-- Visit each computed row component exactly once in the retained
component order, reusing the one original contour compiler. -/
def numberedQrimContactRowsProgram :
    Program QrimRowsInput (List (ℕ × List QrimContact)) qrimRowsInputBits
      (listBitEncoding qrimIssuedContactRowBits) := by
  let raw := projectFirst qrimNumberedRowInputBits.toFinEncoding Rotations
  let parts := (PlanarHom.LocalListRecode.localProgram PN.list).comp (numberedQrimRowPartsProgram.comp raw)
  exact (retainedWordRow numberedQrimOneContactRowProgram).comp ((Program.identity qrimRowsInputBits).fanout parts)

theorem numberedQrimContactRowsProgram_run (input : QrimRowsInput) :
    numberedQrimContactRowsProgram.run input =
      (numberedQrimRowPartsProgram.run input.1).map (fun part => numberedQrimOneContactRowProgram.run (input,part)) := by
  simp [numberedQrimContactRowsProgram]

end SymPlGH.TwoSorted
