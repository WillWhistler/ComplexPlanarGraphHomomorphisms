module

public import SymPlGH.Problem.Folded.FoldedLiveWindowPrepare
public import SymPlGH.Problem.Folded.FoldedRegionRecipeFromPlan
public import SymPlGH.Problem.Folded.FoldedWholeBodyRetirement
public import SymPlGH.Complexity.Structured.OptionBindWithRetained

/-!
# Prepare one numbered whole-region cut

Collect the live coefficient handles in the original site numbering
and append the measured signed cups. The marked incidence and site
column give the component plan and the stable retirement list.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2400

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- A measured region cut. -/
abbrev FoldedRegionMeasuredCut :=
  (RationalRimBodyInput × List (ℕ × ℕ)) × (List (List ℕ) × FoldedSubdivisionWordInput)

/-- A numbered region cut. -/
abbrev FoldedRegionNumberedCut :=
  FoldedRegionRimRows × (List (List ℕ) × FoldedSubdivisionWordInput)

/-- The prepared rows of a region cut. -/
abbrev FoldedRegionPreparedRows :=
  FoldedSubdivisionCoefficientIndex × (List ℕ × (FoldedRegionOwnerPlan × FoldedRegionRecipeRows))

/-- A prepared region cut. -/
abbrev FoldedRegionPreparedCut :=
  FoldedSubdivisionCoefficientIndex × (List ℕ × (FoldedRegionOwnerPlan × FoldedRegionRecipeBody))

abbrev Src_foldedRegionCutPrepare := PlanarHom.Complexity.BitEncoding.nat
abbrev FoldedRegionCutPrepare.Rotations := Src_foldedRegionCutPrepare.list.list.toFinEncoding
open FoldedRegionCutPrepare
abbrev N_foldedRegionCutPrepare := natBitEncoding
abbrev FoldedRegionCutPrepare.Names := listBitEncoding N_foldedRegionCutPrepare
abbrev FoldedRegionCutPrepare.Window := foldedSubdivisionWordInputBits
abbrev FoldedRegionCutPrepare.Coefficients := foldedSubdivisionCoefficientIndexBits
abbrev FoldedRegionCutPrepare.Numbered := numberedFoldedReplayOwnersBits
abbrev FoldedRegionCutPrepare.Index := listBitEncoding (optionBitEncoding N_foldedRegionCutPrepare)
abbrev FoldedRegionCutPrepare.Prepared := prodBitEncoding foldedOwnerRecipeStoreBits Index
abbrev FoldedRegionCutPrepare.Cups := prodBitEncoding N_foldedRegionCutPrepare (listBitEncoding (optionBitEncoding foldedSubdivisionCupWordsBits))
abbrev FoldedRegionCutPrepare.Plan := foldedRegionOwnerPlanBits
abbrev Body_foldedRegionCutPrepare := foldedRegionRecipeBodyBits
abbrev FoldedRegionCutPrepare.Shared := foldedRegionSharedBodyBits
abbrev Marks_foldedRegionCutPrepare := markedBodyIncidenceCode.toFinEncoding
abbrev SiteSides := listBitEncoding boolBitEncoding
abbrev RimRows := foldedRegionRimRowsBits
abbrev RecipeRows := foldedRegionRecipeRowsBits
abbrev WindowRows := prodBitEncoding Rotations Window
abbrev Tails_foldedRegionCutPrepare := (Src_foldedRegionCutPrepare.prod Src_foldedRegionCutPrepare).list.toFinEncoding

/-- The bit encoding of `FoldedRegionMeasuredCut`, as pairs of `foldedRegionRimBits` and
    `WindowRows`. -/
abbrev foldedRegionMeasuredCutBits : BitEncoding FoldedRegionMeasuredCut :=
  prodBitEncoding foldedRegionRimBits WindowRows

/-- The bit encoding of `FoldedRegionNumberedCut`, as pairs of `RimRows` and `WindowRows`. -/
abbrev foldedRegionNumberedCutBits : BitEncoding FoldedRegionNumberedCut :=
  prodBitEncoding RimRows WindowRows

/-- The bit encoding of `FoldedRegionPreparedRows`. -/
abbrev foldedRegionPreparedRowsBits : BitEncoding FoldedRegionPreparedRows :=
  prodBitEncoding Coefficients (prodBitEncoding Names (prodBitEncoding Plan RecipeRows))

/-- The bit encoding of `FoldedRegionPreparedCut`. -/
abbrev foldedRegionPreparedCutBits : BitEncoding FoldedRegionPreparedCut :=
  prodBitEncoding Coefficients (prodBitEncoding Names (prodBitEncoding Plan Body_foldedRegionCutPrepare))

/-- The cup append reads the stable owner directory once in the
entering graph's numbering. This temporary index is shared by all
component recipes of the region. -/
def numberedFoldedCupWindowProgram :
    Program (NumberedFoldedReplayOwners × FoldedSubdivisionWordInput) FoldedSubdivisionCoefficientIndex
      (prodBitEncoding Numbered Window) Coefficients := by
  let old := projectFirst Numbered Window
  let living := (projectFirst liveFoldedReplayOwnersBits Names).comp old
  let stable := (projectSecond liveFoldedReplayOwnersBits Names).comp old
  let sparse := liveFoldedReplayOwnersCoefficientsProgram.comp living
  let compact := foldedCoefficientWindowPriorProgram.comp (sparse.fanout stable)
  exact persistentFoldedSubdivisionCoefficientIndexProgram.comp
    (compact.fanout (projectSecond Numbered Window))

/-- The cup window program prepares the numbered cup window of a folded region. -/
theorem numberedFoldedCupWindowProgram_run (old : NumberedFoldedReplayOwners)
    (window : FoldedSubdivisionWordInput) :
    let prior := foldedCoefficientWindowPriorProgram.run (liveFoldedReplayOwnersCoefficients old.1,old.2)
    numberedFoldedCupWindowProgram.run (old,window) =
      persistentFoldedSubdivisionCoefficientIndexProgram.run (prior,window) := rfl

abbrev Facts := prodBitEncoding Coefficients (prodBitEncoding Names Plan)

def attachFoldedRegionFactsProgram :
    Program (FoldedRegionRecipeRows × (FoldedSubdivisionCoefficientIndex × (List ℕ × FoldedRegionOwnerPlan)))
      FoldedRegionPreparedRows (prodBitEncoding RecipeRows Facts) foldedRegionPreparedRowsBits := by
  let saved := projectFirst RecipeRows Facts
  let facts := projectSecond RecipeRows Facts
  let ready := (projectFirst Coefficients (prodBitEncoding Names Plan)).comp facts
  let tail := (projectSecond Coefficients (prodBitEncoding Names Plan)).comp facts
  let names := (projectFirst Names Plan).comp tail
  let plan := (projectSecond Names Plan).comp tail
  exact ready.fanout (names.fanout (plan.fanout saved))

private theorem attachFoldedRegionFactsProgram_run (rows : FoldedRegionRecipeRows)
    (ready : FoldedSubdivisionCoefficientIndex) (retired : List ℕ) (plan : FoldedRegionOwnerPlan) :
    attachFoldedRegionFactsProgram.run (rows,ready,retired,plan) = (ready,retired,plan,rows) := rfl

attribute [local irreducible] numberedFoldedCupWindowProgram foldedRegionOwnerPlanFromRowsProgram
  foldedRegionRecipeRowsFromPlanProgram foldedWholeBodyRetiredOwnerNamesFromSidesProgram

/-- Issue the actual prepared region rows from numbered cut data.
The original cup window and coefficient index are shared by every cell. -/
def foldedRegionPrepareFromRowsProgram :
    Program (NumberedFoldedReplayOwners × FoldedRegionNumberedCut) (Option FoldedRegionPreparedRows)
      (prodBitEncoding Numbered foldedRegionNumberedCutBits) (optionBitEncoding foldedRegionPreparedRowsBits) := by
  let old := projectFirst Numbered foldedRegionNumberedCutBits
  let cut := projectSecond Numbered foldedRegionNumberedCutBits
  let region := (projectFirst RimRows WindowRows).comp cut
  let suffix := (projectSecond RimRows WindowRows).comp cut
  let window := (projectSecond Rotations Window).comp suffix
  let ready := numberedFoldedCupWindowProgram.comp (old.fanout window)
  let index := (projectSecond foldedOwnerRecipeStoreBits Index).comp ((projectFirst Prepared Cups).comp ready)
  let rotations := (projectFirst Rotations Window).comp suffix
  let plan := foldedRegionOwnerPlanFromRowsProgram.comp (region.fanout (rotations.fanout index))
  let marks := (projectFirst Marks_foldedRegionCutPrepare (prodBitEncoding SiteSides Tails_foldedRegionCutPrepare)).comp region
  let sides := (projectFirst SiteSides Tails_foldedRegionCutPrepare).comp ((projectSecond Marks_foldedRegionCutPrepare (prodBitEncoding SiteSides Tails_foldedRegionCutPrepare)).comp region)
  let retired := foldedWholeBodyRetiredOwnerNamesFromSidesProgram.comp
    (sides.fanout ((projectSecond liveFoldedReplayOwnersBits Names).comp old))
  let sealed := foldedRegionRecipeRowsFromPlanProgram.comp (marks.fanout plan)
  let issue := (optionSome foldedRegionPreparedRowsBits).comp attachFoldedRegionFactsProgram
  exact (bindOptionWithRetained issue ([],[],[])).comp (sealed.fanout (ready.fanout (retired.fanout plan)))

/-- When the recipe rows built from the owner plan exist, preparing from rows returns the cup
    window, the retired owner names, the plan and those rows; otherwise `none`. -/
theorem foldedRegionPrepareFromRowsProgram_run (old : NumberedFoldedReplayOwners) (input : FoldedRegionNumberedCut) :
    let ready := numberedFoldedCupWindowProgram.run (old,input.2.2)
    let retired := foldedWholeBodyRetiredOwnerNamesFromSidesProgram.run (input.1.2.1,old.2)
    let plan := foldedRegionOwnerPlanFromRowsProgram.run (input.1,input.2.1,ready.1.2)
    let sealed := foldedRegionRecipeRowsFromPlanProgram.run (input.1.1,plan)
    foldedRegionPrepareFromRowsProgram.run (old,input) = sealed.map (fun rows => (ready,retired,plan,rows)) := by
  intro ready retired plan sealed
  simp only [foldedRegionPrepareFromRowsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,bindOptionWithRetained_run,optionSome_run,attachFoldedRegionFactsProgram_run]
  change sealed.bind (fun rows => some (ready,retired,plan,rows)) = _
  cases sealed <;> rfl

abbrev Rows_foldedRegionCutPrepare := foldedRegionPreparedRowsBits
abbrev ReadyTail := prodBitEncoding Names (prodBitEncoding Plan RecipeRows)
abbrev Input_foldedRegionCutPrepare := prodBitEncoding Numbered foldedRegionMeasuredCutBits

def retainFoldedRegionContextProgram :
    Program (FoldedRegionPreparedRows × FoldedRegionSharedBody) FoldedRegionPreparedCut
      (prodBitEncoding Rows_foldedRegionCutPrepare Shared) foldedRegionPreparedCutBits := by
  let issued := projectFirst Rows_foldedRegionCutPrepare Shared
  let ready := (projectFirst Coefficients ReadyTail).comp issued
  let tail := (projectSecond Coefficients ReadyTail).comp issued
  let names := (projectFirst Names (prodBitEncoding Plan RecipeRows)).comp tail
  let components := (projectSecond Names (prodBitEncoding Plan RecipeRows)).comp tail
  let plan := (projectFirst Plan RecipeRows).comp components
  let rows := (projectSecond Plan RecipeRows).comp components
  let archived := (projectSecond Rows_foldedRegionCutPrepare Shared).fanout rows
  exact ready.fanout (names.fanout (plan.fanout archived))

private theorem retainFoldedRegionContextProgram_run (prepared : FoldedRegionPreparedRows)
    (shared : FoldedRegionSharedBody) :
    retainFoldedRegionContextProgram.run (prepared,shared) =
      (prepared.1,prepared.2.1,prepared.2.2.1,shared,prepared.2.2.2) := rfl

attribute [local irreducible] foldedRegionPrepareFromRowsProgram foldedRegionRimRowsProgram

/-- Prepare the region and retain its marked incidence and rotations
for the terminal reader. -/
def foldedRegionPrepareNumberedCutProgram :
    Program (NumberedFoldedReplayOwners × FoldedRegionNumberedCut) (Option FoldedRegionPreparedCut)
      (prodBitEncoding Numbered foldedRegionNumberedCutBits) (optionBitEncoding foldedRegionPreparedCutBits) := by
  let cut := projectSecond Numbered foldedRegionNumberedCutBits
  let rim := (projectFirst RimRows WindowRows).comp cut
  let window := (projectSecond RimRows WindowRows).comp cut
  let shared := ((projectFirst Marks_foldedRegionCutPrepare (prodBitEncoding SiteSides Tails_foldedRegionCutPrepare)).comp rim).fanout
    ((projectFirst Rotations Window).comp window)
  let archive := (optionSome foldedRegionPreparedCutBits).comp retainFoldedRegionContextProgram
  exact (bindOptionWithRetained archive default).comp (foldedRegionPrepareFromRowsProgram.fanout shared)

/-- Preparing a numbered cut is preparing from rows, with the input's rows and cut inserted before
    the recipe rows. -/
theorem foldedRegionPrepareNumberedCutProgram_run (old : NumberedFoldedReplayOwners)
    (input : FoldedRegionNumberedCut) :
    let prepared := foldedRegionPrepareFromRowsProgram.run (old,input)
    foldedRegionPrepareNumberedCutProgram.run (old,input) = prepared.map (fun rows =>
      (rows.1,rows.2.1,rows.2.2.1,(input.1.1,input.2.1),rows.2.2.2)) := by
  intro prepared
  simp only [foldedRegionPrepareNumberedCutProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,bindOptionWithRetained_run,optionSome_run,retainFoldedRegionContextProgram_run]
  change prepared.bind (fun rows => some (rows.1,rows.2.1,rows.2.2.1,(input.1.1,input.2.1),rows.2.2.2)) = _
  cases prepared <;> rfl

attribute [local irreducible] foldedRegionPrepareNumberedCutProgram

/-- Read the same finite cut from the original rational front end. -/
def foldedRegionPrepareCutProgram :
    Program (NumberedFoldedReplayOwners × FoldedRegionMeasuredCut) (Option FoldedRegionPreparedCut)
      Input_foldedRegionCutPrepare (optionBitEncoding foldedRegionPreparedCutBits) := by
  let old := projectFirst Numbered foldedRegionMeasuredCutBits
  let measured := projectSecond Numbered foldedRegionMeasuredCutBits
  let rim := (projectFirst foldedRegionRimBits WindowRows).comp measured
  let window := (projectSecond foldedRegionRimBits WindowRows).comp measured
  exact foldedRegionPrepareNumberedCutProgram.comp (old.fanout ((foldedRegionRimRowsProgram.comp rim).fanout window))

/-- The prepare program prepares a numbered whole-region cut. -/
theorem foldedRegionPrepareCutProgram_atNumbered (old : NumberedFoldedReplayOwners)
    (input : FoldedRegionMeasuredCut) :
    foldedRegionPrepareCutProgram.run (old,input) =
      foldedRegionPrepareNumberedCutProgram.run (old,foldedRegionRimRowsProgram.run input.1,input.2) := rfl

/-- The prepare cut program prepares the region from its rim rows. -/
theorem foldedRegionPrepareCutProgram_atRows (old : NumberedFoldedReplayOwners)
    (input : FoldedRegionMeasuredCut) :
    let prepared := foldedRegionPrepareFromRowsProgram.run (old,foldedRegionRimRowsProgram.run input.1,input.2)
    foldedRegionPrepareCutProgram.run (old,input) = prepared.map (fun rows =>
      (rows.1,rows.2.1,rows.2.2.1,FoldedRegionSharedBody.ofRational input.1.1 input.2.1,rows.2.2.2)) := by
  rcases input with ⟨⟨rim,tails⟩,rotations,window⟩
  rw [foldedRegionPrepareCutProgram_atNumbered,foldedRegionPrepareNumberedCutProgram_run,foldedRegionRimRowsProgram_run]

/-- When the recipe body built from the owner plan exists, preparing a region cut returns the cup
    window, the retired owner names, the plan and that body; otherwise `none`. -/
theorem foldedRegionPrepareCutProgram_run (old : NumberedFoldedReplayOwners) (input : FoldedRegionMeasuredCut) :
    let ready := numberedFoldedCupWindowProgram.run (old,input.2.2)
    let retired := foldedWholeBodyRetiredOwnerNamesProgram.run (input.1.1,old.2)
    let plan := foldedRegionOwnerPlanProgram.run (input.1,input.2.1,ready.1.2)
    let sealedBody := foldedRegionRecipeBodyFromPlanProgram.run (FoldedRegionSharedBody.ofRational input.1.1 input.2.1,
        plan)
    foldedRegionPrepareCutProgram.run (old,input) = sealedBody.map (fun body => (ready,retired,plan,body)) := by
  rcases input with ⟨⟨rim,tails⟩,rotations,window⟩
  rw [foldedRegionPrepareCutProgram_atRows,foldedRegionPrepareFromRowsProgram_run]
  dsimp only
  have plan := foldedRegionOwnerPlanFromRowsProgram_atRational
    ((rim,tails),rotations,(numberedFoldedCupWindowProgram.run (old,window)).1.2)
  dsimp only at plan
  rw [plan,foldedRegionRecipeBodyFromPlanProgram_fromRows]
  simp only [foldedRegionRimRowsProgram_run,foldedWholeBodyRetiredOwnerNamesFromSidesProgram_run,
    foldedWholeBodyRetiredOwnerNamesProgram_run,Option.map_map,Function.comp_def]

end SymPlGH.Record
