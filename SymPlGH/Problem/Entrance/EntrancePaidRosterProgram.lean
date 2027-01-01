module

public import SymPlGH.Problem.Entrance.EntrancePaidTemplateRows
public import SymPlGH.Problem.Entrance.EntranceSharedRailNumbers
public import SymPlGH.Problem.Native.NativeRailQuery
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.UnaryConversion
public import PlanarHom.MaterializedFieldListMachines
public import PlanarHom.SourceListRecode

/-!
# Compile all paid entrance rows into one numbered layout

Each original midpoint has one selected comparison label and its
old output address word. The compiler appends two new names per
shore at each midpoint and keeps every original paid field factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} (P : Presentation l r)

abbrev U_entrancePaidRosterProgram := unaryNatBitEncoding
abbrev N_entrancePaidRosterProgram := natBitEncoding
abbrev Counts_entrancePaidRosterProgram := prodBitEncoding U_entrancePaidRosterProgram U_entrancePaidRosterProgram
abbrev EntrancePaidRosterProgram.Names := listBitEncoding templateSocketBits
open EntrancePaidRosterProgram
abbrev Key_entrancePaidRosterProgram := prodBitEncoding boolBitEncoding (prodBitEncoding N_entrancePaidRosterProgram N_entrancePaidRosterProgram)
abbrev EntrancePaidRosterProgram.Shared := prodBitEncoding (prodBitEncoding Names Names) Names
abbrev EntrancePaidRosterProgram.Paid (P : Presentation l r) := listBitEncoding (paidEntranceTemplateBits P)

/-- Read the selected comparison key and the retained old output slots. -/
abbrev EntranceComparisonSelection := PrintedEntranceLabel × List TemplateSocket

/-- The bit encoding of `EntranceComparisonSelection`, as pairs of `Key` and `Names`. -/
abbrev entranceComparisonSelectionBits : BitEncoding EntranceComparisonSelection := prodBitEncoding Key_entrancePaidRosterProgram Names

/-- Original shore counts, retained paid pieces, and midpoint rows in
original occurrence order. -/
abbrev EntrancePaidRosterInput := (ℕ × ℕ) × (List (PaidEntranceTemplate P) × List EntranceComparisonSelection)

/-- The bit encoding of `EntrancePaidRosterInput P`. -/
abbrev entrancePaidRosterInputBits : BitEncoding (EntrancePaidRosterInput P) :=
  prodBitEncoding Counts_entrancePaidRosterProgram (prodBitEncoding (Paid P) (listBitEncoding entranceComparisonSelectionBits))

abbrev EntrancePaidRosterProgram.Index := prodBitEncoding N_entrancePaidRosterProgram entranceComparisonSelectionBits
abbrev EntrancePaidRosterProgram.Selections := listBitEncoding entranceComparisonSelectionBits
abbrev Input_entrancePaidRosterProgram := prodBitEncoding Counts_entrancePaidRosterProgram Index

/-- Attach the two computed bank address pairs to one selected midpoint. -/
def numberedPaidEntranceRowProgram (write : Program (PrintedEntranceLabel × CompletedEntranceSharedPorts)
    (List (PaidEntranceTemplate P)) (prodBitEncoding Key_entrancePaidRosterProgram Shared) (Paid P)) :
    Program ((ℕ × ℕ) × (ℕ × EntranceComparisonSelection)) (List (PaidEntranceTemplate P)) Input_entrancePaidRosterProgram (Paid P) := by
  let counts := projectFirst Counts_entrancePaidRosterProgram Index
  let index := (projectFirst N_entrancePaidRosterProgram entranceComparisonSelectionBits).comp (projectSecond Counts_entrancePaidRosterProgram Index)
  let numbered := (projectSecond N_entrancePaidRosterProgram entranceComparisonSelectionBits).comp (projectSecond Counts_entrancePaidRosterProgram Index)
  let leftBase := (unaryToBinary.comp (projectFirst U_entrancePaidRosterProgram U_entrancePaidRosterProgram)).comp counts
  let rightBase := (unaryToBinary.comp (projectSecond U_entrancePaidRosterProgram U_entrancePaidRosterProgram)).comp counts
  let left := (entranceVacuumSocketsProgram false).comp (leftBase.fanout index)
  let right := (entranceVacuumSocketsProgram true).comp (rightBase.fanout index)
  let old := (projectSecond Key_entrancePaidRosterProgram Names).comp numbered
  let key := (projectFirst Key_entrancePaidRosterProgram Names).comp numbered
  exact write.comp (key.fanout ((right.fanout left).fanout old))

/-- The row program writes the numbered paid entrance row. -/
theorem numberedPaidEntranceRowProgram_run (write : Program (PrintedEntranceLabel × CompletedEntranceSharedPorts)
    (List (PaidEntranceTemplate P)) (prodBitEncoding Key_entrancePaidRosterProgram Shared) (Paid P))
    (oldLeft oldRight index : ℕ) (pick : EntranceComparisonSelection) :
    (numberedPaidEntranceRowProgram P write).run ((oldLeft,oldRight),(index,pick)) =
      write.run (pick.1,
        ((List.ofFn (fun i : Fin 2 => (true,oldRight+(i.val+2*index))),
          List.ofFn (fun i : Fin 2 => (false,oldLeft+(i.val+2*index)))),pick.2)) := by
  simp only [numberedPaidEntranceRowProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    unaryToBinary_run,entranceVacuumSocketsProgram_run]

/-- Emit the retained rows followed by the completed comparison and two
source rows at each original numbered midpoint. -/
def paidEntranceRosterRowsProgram (write : Program (PrintedEntranceLabel × CompletedEntranceSharedPorts)
    (List (PaidEntranceTemplate P)) (prodBitEncoding Key_entrancePaidRosterProgram Shared) (Paid P)) :
    Program (EntrancePaidRosterInput P) (List (PaidEntranceTemplate P)) (entrancePaidRosterInputBits P) (Paid P) := by
  let counts := projectFirst Counts_entrancePaidRosterProgram (prodBitEncoding (Paid P) Selections)
  let columns := projectSecond Counts_entrancePaidRosterProgram (prodBitEncoding (Paid P) Selections)
  let retained := (projectFirst (Paid P) Selections).comp columns
  let select := (projectSecond (Paid P) Selections).comp columns
  let positions := (enumerateFramedList entranceComparisonSelectionBits).comp select
  let rows := (retainedWordRow (numberedPaidEntranceRowProgram P write)).comp (counts.fanout positions)
  let stack := (flattenFramedList (paidEntranceTemplateBits P)).comp rows
  exact (appendFramedList (paidEntranceTemplateBits P)).comp (retained.fanout stack)

/-- The roster program writes all paid entrance rows. -/
theorem paidEntranceRosterRowsProgram_run (write : Program (PrintedEntranceLabel × CompletedEntranceSharedPorts)
    (List (PaidEntranceTemplate P)) (prodBitEncoding Key_entrancePaidRosterProgram Shared) (Paid P))
    (counts : ℕ × ℕ) (retained : List (PaidEntranceTemplate P)) (selected : List EntranceComparisonSelection) :
    (paidEntranceRosterRowsProgram P write).run (counts,(retained,selected)) =
      retained ++ (selected.mapIdx fun i pick => (numberedPaidEntranceRowProgram P write).run (counts,(i,pick))).flatten := by
  simp only [paidEntranceRosterRowsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    enumerateFramedList_run,retainedWordRow_run,flattenFramedList_run,appendFramedList_run,
    List.mapIdx_eq_ofFn,List.map_ofFn]
  rfl

/-- Reserve the two new names per selected comparison on each shore.
The two original counts and the comparison list both pay for their
contribution to the unary count output. -/
def paidEntranceShoreCountsProgram : Program (EntrancePaidRosterInput P) (ℕ × ℕ)
    (entrancePaidRosterInputBits P) Counts_entrancePaidRosterProgram := by
  let counts := projectFirst Counts_entrancePaidRosterProgram (prodBitEncoding (Paid P) Selections)
  let selected := (projectSecond (Paid P) Selections).comp (projectSecond Counts_entrancePaidRosterProgram (prodBitEncoding (Paid P) Selections))
  let n := (framedListLengthUnary entranceComparisonSelectionBits).comp selected
  let suffix := addUnary.comp (n.fanout n)
  exact (addUnary.comp (((projectFirst U_entrancePaidRosterProgram U_entrancePaidRosterProgram).comp counts).fanout suffix)).fanout
    (addUnary.comp (((projectSecond U_entrancePaidRosterProgram U_entrancePaidRosterProgram).comp counts).fanout suffix))

/-- The shore counts program adds twice the number of selected entrances to each of the two shore
    counts. -/
theorem paidEntranceShoreCountsProgram_run (counts : ℕ × ℕ) (retained : List (PaidEntranceTemplate P))
    (selected : List EntranceComparisonSelection) :
    (paidEntranceShoreCountsProgram P).run (counts,(retained,selected)) =
      (counts.1+selected.length*2,counts.2+selected.length*2) := by
  simp only [paidEntranceShoreCountsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    framedListLengthUnary_run,addUnary_run,Nat.mul_two]

def EntrancePaidRosterProgram.scaleProduct : Program (List (PaidEntranceTemplate P)) P.field.K
    (Paid P) (paidEntranceFieldBits P) := by
  let E := PlanarHom.Complexity.numberFieldEncoding P.field.planarHomBasis
  let F := paidEntranceFieldBits P
  let values := mapFramedList (projectSecond (templateOccurrenceBits P) F)
  let list := (PlanarHom.SourceListRecode.program E).comp values
  let multiply := Program.ofPolytime E.list.toFinEncoding F List.prod
    (PlanarHom.MaterializedFieldListMachines.fp_product P.field.planarHomBasis)
  exact multiply.comp list

private theorem scaleProduct_run (xs : List (PaidEntranceTemplate P)) :
    (scaleProduct P).run xs = (xs.map Prod.snd).prod := rfl

/-- Write the deterministically numbered layout and the product of
all original paid field factors with the same source rows. -/
def paidEntranceLayoutProgram (write : Program (PrintedEntranceLabel × CompletedEntranceSharedPorts)
    (List (PaidEntranceTemplate P)) (prodBitEncoding Key_entrancePaidRosterProgram Shared) (Paid P)) :
    Program (EntrancePaidRosterInput P) (NativeRailPlacement × P.field.K)
      (entrancePaidRosterInputBits P) (prodBitEncoding nativeRailPlacementBits (paidEntranceFieldBits P)) := by
  let rows := paidEntranceRosterRowsProgram P write
  let roster := (mapFramedList (projectFirst (templateOccurrenceBits P) (paidEntranceFieldBits P))).comp rows
  let layout := (templateRosterProgram P).comp ((paidEntranceShoreCountsProgram P).fanout roster)
  exact layout.fanout ((scaleProduct P).comp rows)

/-- The layout program writes the paid entrance layout. -/
theorem paidEntranceLayoutProgram_run (write : Program (PrintedEntranceLabel × CompletedEntranceSharedPorts)
    (List (PaidEntranceTemplate P)) (prodBitEncoding Key_entrancePaidRosterProgram Shared) (Paid P)) (input : EntrancePaidRosterInput P) :
    let rows := (paidEntranceRosterRowsProgram P write).run input
    let counts := (paidEntranceShoreCountsProgram P).run input
    (paidEntranceLayoutProgram P write).run input = ((templateRosterProgram P).run (counts,rows.map Prod.fst),
      (rows.map Prod.snd).prod) := by
  simp only [paidEntranceLayoutProgram,Program.comp_run,Program.fanout_run,mapFramedList_run,scaleProduct_run]
  rfl

end SymPlGH.TwoSorted.NativeSourceOneRoster
