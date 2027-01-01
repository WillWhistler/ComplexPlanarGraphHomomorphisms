module

public import SymPlGH.Problem.Rational.RationalRimBodyTree
public import SymPlGH.Problem.Rooted.RootedBodyRosterProgram
public import PlanarHom.SourceListRecode
public import PlanarHom.LocalListRecode

/-!
# Generate the body graft history from numbered half-edges

The root address and anchor select the original starting rotation.
The same graft compiler accepts either supplied marks or marks read
from a rational window.
-/

@[expose] public section

namespace SymPlGH

open SymPlGH SymPlGH.Complexity.Structured
open PlanarHom.Complexity PairProjectionMachines

abbrev N_rationalRimBodyGrafts := natBitEncoding
abbrev SN := PlanarHom.Complexity.BitEncoding.nat
abbrev Rows_rationalRimBodyGrafts := SN.list.list
abbrev RationalRimBodyGrafts.Root := prodBitEncoding N_rationalRimBodyGrafts N_rationalRimBodyGrafts
open RationalRimBodyGrafts
abbrev Input_rationalRimBodyGrafts := rationalRimBodyInputEncoding
abbrev RationalRimBodyGrafts.Context := prodBitEncoding Rows_rationalRimBodyGrafts.toFinEncoding Root
private abbrev Flag := prodBitEncoding N_rationalRimBodyGrafts boolBitEncoding
abbrev RationalRimBodyGrafts.Edit := SN.prod (SN.prod SN.list)

/-- The input of the body graft history: the rational rim body input, the rotation rows and the
    root. -/
abbrev RationalBodyGraftInput := RationalRimBodyInput × (List (List ℕ) × (ℕ × ℕ))

/-- The bit encoding of `RationalBodyGraftInput`, as pairs of `Input` and `Context`. -/
abbrev rationalBodyGraftInputEncoding : SymPlGH.BitEncoding RationalBodyGraftInput :=
  prodBitEncoding Input_rationalRimBodyGrafts Context

/-- The marked form of the body graft input: the marked body incidence, the rotation rows and the
    root. -/
abbrev MarkedBodyGraftInput := MarkedBodyIncidence × (List (List ℕ) × (ℕ × ℕ))

private abbrev SB := PlanarHom.Complexity.BitEncoding.bool
private abbrev SourceMark := SB.prod (SN.prod SN)
private abbrev Marks := SourceMark.list
abbrev RationalRimBodyGrafts.Marked := markedBodyIncidenceCode.toFinEncoding

/-- The bit encoding of `MarkedBodyGraftInput`, as pairs of `Marked` and `Context`. -/
abbrev markedBodyGraftInputEncoding : SymPlGH.BitEncoding MarkedBodyGraftInput :=
  prodBitEncoding Marked Context

/-- Read the half-edge marks without changing the rotations or chosen root. -/
noncomputable def markRationalBodyGraftInputProgram :
    Program RationalBodyGraftInput MarkedBodyGraftInput
      rationalBodyGraftInputEncoding markedBodyGraftInputEncoding :=
  (rationalRimBodyIncidenceProgram.comp (projectFirst Input_rationalRimBodyGrafts Context)).fanout (projectSecond Input_rationalRimBodyGrafts Context)

abbrev RationalRimBodyGrafts.Code := PlanarHom.Complexity.BitEncoding.ofLocal markedBodyGraftInputEncoding

noncomputable def markedGraftContext (input : MarkedBodyGraftInput) :
    BodyEditContext × (ℕ × ℕ) :=
  let selected := (numberedBodyTreeProgram.run (input.1.2,input.2.2.1)).map (Prod.fst ∘ Prod.snd)
  ((selected,input.2.1),input.2.2)

private noncomputable def localBodyEdgeMark :
    Program BodyEdgeMark BodyEdgeMark SourceMark.toFinEncoding bodyEdgeMarkBits := by
  let present := (fp_fst SB (SN.prod SN)).toLocalProgram boolBitEncoding (fun _ => rfl)
  let ends := fp_snd SB (SN.prod SN)
  let tail := (ends.comp (fp_fst SN SN)).toLocalProgram N_rationalRimBodyGrafts (fun _ => rfl)
  let head := (ends.comp (fp_snd SN SN)).toLocalProgram N_rationalRimBodyGrafts (fun _ => rfl)
  exact present.fanout (tail.fanout head)

private theorem localBodyEdgeMark_run (row : BodyEdgeMark) : localBodyEdgeMark.run row = row := rfl

private noncomputable def markedHalfEdgesProgram :
    Program MarkedBodyIncidence (List BodyEdgeMark) Marked (listBitEncoding bodyEdgeMarkBits) :=
  let rows := (fp_snd PlanarHom.Complexity.BitEncoding.unaryNat Marks).toLocalProgram
    Marks.toFinEncoding (fun _ => rfl)
  (mapFramedList localBodyEdgeMark).comp ((PlanarHom.LocalListRecode.localProgram SourceMark).comp rows)

private theorem markedHalfEdgesProgram_run (input : MarkedBodyIncidence) :
    markedHalfEdgesProgram.run input = input.2 := by
  simp only [markedHalfEdgesProgram,Program.comp_run,mapFramedList_run,funext localBodyEdgeMark_run]
  change List.map id ((PlanarHom.LocalListRecode.localProgram SourceMark).run input.2) = input.2
  rw [PlanarHom.LocalListRecode.localProgram_run,List.map_id]

attribute [local irreducible] numberedBodyTreeProgram markedHalfEdgesProgram

private theorem fp_markedGraftSelected :
    FP Code SN.list (fun input : MarkedBodyGraftInput =>
      (numberedBodyTreeProgram.run (input.1.2,input.2.2.1)).map (Prod.fst ∘ Prod.snd)) := by
  let halfEdges := markedHalfEdgesProgram.comp (projectFirst Marked Context)
  let more := projectSecond Marked Context
  let root := (projectSecond Rows_rationalRimBodyGrafts.toFinEncoding Root).comp more
  let address := (projectFirst N_rationalRimBodyGrafts N_rationalRimBodyGrafts).comp root
  let tree := numberedBodyTreeProgram.comp (halfEdges.fanout address)
  let record := (projectFirst N_rationalRimBodyGrafts boolBitEncoding).comp (projectSecond N_rationalRimBodyGrafts Flag)
  let selected := (PlanarHom.SourceListRecode.program SN).comp ((mapFramedList record).comp tree)
  have selectedFP : FP Code SN.list selected.run :=
    (FP.ofLocalProgram selected).transportOutput (fun _ => rfl)
  refine selectedFP.congr ?_
  intro a
  have treeRun : tree.run a = numberedBodyTreeProgram.run (a.1.2,a.2.2.1) := by
    change numberedBodyTreeProgram.run (markedHalfEdgesProgram.run a.1,a.2.2.1) = _
    rw [markedHalfEdgesProgram_run]
  change (PlanarHom.SourceListRecode.program SN).run (((mapFramedList record).comp tree).run a) = _
  rw [PlanarHom.SourceListRecode.program_run,Program.comp_run,mapFramedList_run,treeRun]
  rfl

private theorem fp_markedGraftRows : FP Code Rows_rationalRimBodyGrafts (fun input : MarkedBodyGraftInput => input.2.1) := by
  let rows := (projectFirst Rows_rationalRimBodyGrafts.toFinEncoding Root).comp (projectSecond Marked Context)
  have compiled : FP Code Rows_rationalRimBodyGrafts rows.run := (FP.ofLocalProgram rows).transportOutput (fun _ => rfl)
  exact compiled.congr (fun _ => rfl)

private theorem fp_markedGraftRoot : FP Code (SN.prod SN) (fun input : MarkedBodyGraftInput => input.2.2) := by
  let root := (projectSecond Rows_rationalRimBodyGrafts.toFinEncoding Root).comp (projectSecond Marked Context)
  let address := (projectFirst N_rationalRimBodyGrafts N_rationalRimBodyGrafts).comp root
  let anchor := (projectSecond N_rationalRimBodyGrafts N_rationalRimBodyGrafts).comp root
  have addressFP : FP Code SN address.run := (FP.ofLocalProgram address).transportOutput (fun _ => rfl)
  have anchorFP : FP Code SN anchor.run := (FP.ofLocalProgram anchor).transportOutput (fun _ => rfl)
  exact (addressFP.pair anchorFP).congr (fun _ => rfl)

theorem fp_markedGraftContext :
    FP Code ((SN.list.prod Rows_rationalRimBodyGrafts).prod (SN.prod SN)) markedGraftContext :=
  (fp_markedGraftSelected.pair fp_markedGraftRows).pair fp_markedGraftRoot

/-- Write the root contour and graft instructions from the marked
original half-edge row, original rotations and chosen root. -/
noncomputable def markedBodyGraftsProgram :
    Program MarkedBodyGraftInput (List ℕ × List BodyEdit) markedBodyGraftInputEncoding
      (SN.list.prod Edit.list).toFinEncoding :=
  Program.ofPolytime markedBodyGraftInputEncoding (SN.list.prod Edit.list).toFinEncoding
    (numberedRootedBodyForestRoster ∘ markedGraftContext)
    (FP.comp fp_markedGraftContext fp_numberedRootedBodyForestRoster)

/-- Classify the rational window before running the numbered graft compiler. -/
noncomputable def rationalRimBodyGraftsProgram :
    Program RationalBodyGraftInput (List ℕ × List BodyEdit) rationalBodyGraftInputEncoding
      (SN.list.prod Edit.list).toFinEncoding :=
  markedBodyGraftsProgram.comp markRationalBodyGraftInputProgram

end SymPlGH
