module

public import SymPlGH.Problem.Folded.FoldedRegionRecipeData
public import SymPlGH.Problem.Folded.FoldedRegionComponentReferences
public import SymPlGH.Problem.Swept.SweptPaidCapContour
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.OptionBindWithRetained

/-!
# Save the whole folded body with one shared measured context

Each component retains just its original root, paid caps, and earlier
coefficient handles. Its graft program is recovered from the one
shared marked incidence and original rotation. Closed cells precede
the corresponding scalar word, and open cells use the saved insertions.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2500

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarHom.Complexity PairProjectionMachines

/-- A cap frame: two lists of numbers. -/
abbrev FoldedRegionCapFrame := List ℕ × List ℕ

/-- The framed rows of the region components. -/
abbrev FoldedRegionFramedRows :=
  List (FoldedRegionComponentRead × FoldedRegionCapFrame) ×
    (List (FoldedRegionComponentRead × FoldedRegionCapFrame) × List BodyEdit)

/-- The rows of the region recipe. -/
abbrev FoldedRegionRecipeRows :=
  List FoldedRegionRecipeComponent × (List FoldedRegionRecipeComponent × List BodyEdit)

abbrev N_foldedRegionRecipeBody := natBitEncoding
abbrev Src_foldedRegionRecipeBody := PlanarHom.Complexity.BitEncoding.nat
abbrev FoldedFoldedRegionRecipeBody.SL := Src_foldedRegionRecipeBody.list
open FoldedFoldedRegionRecipeBody
abbrev Edits_foldedRegionRecipeBody := (Src_foldedRegionRecipeBody.prod (Src_foldedRegionRecipeBody.prod SL)).list
abbrev EditBits := Edits_foldedRegionRecipeBody.toFinEncoding
abbrev FoldedFoldedRegionRecipeBody.Roots := foldedRegionComponentRootBits
abbrev FoldedFoldedRegionRecipeBody.Handles := listBitEncoding N_foldedRegionRecipeBody
abbrev FoldedFoldedRegionRecipeBody.Read := foldedRegionComponentReadBits
abbrev FoldedFoldedRegionRecipeBody.Trace := (SL.prod Edits_foldedRegionRecipeBody).toFinEncoding
abbrev ReadTail := prodBitEncoding Handles (optionBitEncoding Handles)
abbrev FoldedFoldedRegionRecipeBody.Shared := foldedRegionSharedBodyBits
abbrev FoldedFoldedRegionRecipeBody.Frame := (SL.prod SL).toFinEncoding
abbrev Input_foldedRegionRecipeBody := prodBitEncoding Read Frame

abbrev FoldedFoldedRegionRecipeBody.Saved := foldedRegionRecipeComponentBits
abbrev CapInputs := listBitEncoding Input_foldedRegionRecipeBody

/-- The bit encoding of `FoldedRegionCapFrame`. -/
abbrev foldedRegionCapFrameBits : SymPlGH.BitEncoding FoldedRegionCapFrame := Frame

/-- The bit encoding of `FoldedRegionFramedRows`. -/
abbrev foldedRegionFramedRowsBits : SymPlGH.BitEncoding FoldedRegionFramedRows :=
  prodBitEncoding CapInputs (prodBitEncoding CapInputs EditBits)

/-- The bit encoding of `FoldedRegionRecipeRows`. -/
abbrev foldedRegionRecipeRowsBits : SymPlGH.BitEncoding FoldedRegionRecipeRows :=
  prodBitEncoding (listBitEncoding Saved) (prodBitEncoding (listBitEncoding Saved) EditBits)

def foldedRegionCapEditsProgram : Program FoldedRegionCapFrame (List BodyEdit) Frame EditBits :=
  Program.ofPolytime Frame EditBits (Prod.snd ∘ numberedBodyResidualRoster)
    (fp_numberedBodyResidualRoster.comp (fp_snd SL Edits_foldedRegionRecipeBody))

/-- The saved cell is issued after its actual coefficient lookup.
Its cap edits are computed from the literal residual/cap contour. -/
def foldedRegionRecipeComponentProgram :
    Program (FoldedRegionComponentRead × FoldedRegionCapFrame) (Option FoldedRegionRecipeComponent)
      Input_foldedRegionRecipeBody (optionBitEncoding Saved) := by
  let supplied := projectFirst Read Frame
  let root := (projectFirst Roots (prodBitEncoding Trace ReadTail)).comp supplied
  let history := (projectSecond Roots (prodBitEncoding Trace ReadTail)).comp supplied
  let handles := (projectSecond Handles (optionBitEncoding Handles)).comp
    ((projectSecond Trace ReadTail).comp history)
  let caps := foldedRegionCapEditsProgram.comp (projectSecond Read Frame)
  let prefixBits := prodBitEncoding Roots EditBits
  let marker := projectSecond Handles prefixBits
  let pack := ((projectFirst Roots EditBits).comp marker).fanout
    (((projectSecond Roots EditBits).comp marker).fanout (projectFirst Handles prefixBits))
  let put := (mapOptionWithRetained pack []).comp (handles.fanout (root.fanout caps))
  exact (mapOptionProgram (projectSecond Handles Saved) ([],(0,0,0),[],[])).comp put

/-- Seal the ordered component and insertion rows once every rooted
component supplies its earlier coefficient references. -/
def foldedRegionRecipeRowsProgram :
    Program FoldedRegionFramedRows (Option FoldedRegionRecipeRows)
      foldedRegionFramedRowsBits (optionBitEncoding foldedRegionRecipeRowsBits) := by
  let openTail := prodBitEncoding CapInputs EditBits
  let opened := (mapFramedList foldedRegionRecipeComponentProgram).comp (projectFirst CapInputs openTail)
  let tail := projectSecond CapInputs openTail
  let sealed := (mapFramedList foldedRegionRecipeComponentProgram).comp ((projectFirst CapInputs EditBits).comp tail)
  let edits := (projectSecond CapInputs EditBits).comp tail
  let complete := allBoolFramedListProgram.comp (mapFramedList (optionIsSome Saved))
  let ok := andBoolProgram.comp ((complete.comp opened).fanout (complete.comp sealed))
  let compact := compactOptionFramedList Saved ((0,0,0),[],[])
  let result := (compact.comp opened).fanout ((compact.comp sealed).fanout edits)
  let reply := optionBitEncoding foldedRegionRecipeRowsBits
  exact (selectByBool reply).comp (ok.fanout
    (((optionSome foldedRegionRecipeRowsBits).comp result).fanout (constant foldedRegionFramedRowsBits reply none)))

/-- Attach the context retained by the archive format. -/
def attachFoldedRegionRecipeRowsProgram :
    Program (Option FoldedRegionRecipeRows × FoldedRegionSharedBody) (Option FoldedRegionRecipeBody)
      (prodBitEncoding (optionBitEncoding foldedRegionRecipeRowsBits) Shared)
      (optionBitEncoding foldedRegionRecipeBodyBits) :=
  bindOptionWithRetained
    ((optionSome foldedRegionRecipeBodyBits).comp (swapProduct foldedRegionRecipeRowsBits Shared)) ([],[],[])

/-- Attaching recipe rows pairs the shared body with the saved rows when they exist, and gives
    `none` otherwise. -/
theorem attachFoldedRegionRecipeRowsProgram_run (rows : Option FoldedRegionRecipeRows)
    (shared : FoldedRegionSharedBody) :
    attachFoldedRegionRecipeRowsProgram.run (rows,shared) = rows.map (fun saved => (shared,saved)) := by
  simp only [attachFoldedRegionRecipeRowsProgram,bindOptionWithRetained_run,Program.comp_run,
    optionSome_run,swapProduct_run]
  cases rows <;> rfl

end SymPlGH.Record
