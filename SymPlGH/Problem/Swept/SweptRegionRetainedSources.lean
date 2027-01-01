module

public import SymPlGH.Problem.Folded.FoldedOwnerRecipeSources

/-!
# Retain both shores when fusing an old-only swept region
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2300

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_sweptRegionRetainedSources := natBitEncoding
abbrev SweptRegionRetainedSources.O := optionBitEncoding N_sweptRegionRetainedSources
open SweptRegionRetainedSources
abbrev SweptRegionRetainedSources.Key := optionBitEncoding (prodBitEncoding N_sweptRegionRetainedSources N_sweptRegionRetainedSources)
abbrev SweptRegionRetainedSources.Labels := prodBitEncoding O O
abbrev SweptRegionRetainedSources.Roster := listBitEncoding foldedVacuumSourceBits
abbrev SweptRegionRetainedSources.Archive := foldedOwnerSourceArchiveBits
abbrev Rows_sweptRegionRetainedSources := prodBitEncoding Roster Archive
abbrev SweptRegionRetainedSources.In := prodBitEncoding Labels Rows_sweptRegionRetainedSources

/-- The bit encoding of `FoldedOwnerVacuumRow × FoldedOwnerSourceArchive`, as pairs of
    `foldedOwnerVacuumRowBits` and `Archive`. -/
abbrev sweptRegionRetainedSourcesBits : BitEncoding (FoldedOwnerVacuumRow × FoldedOwnerSourceArchive) :=
  prodBitEncoding foldedOwnerVacuumRowBits Archive

/-- The vacuum row and source archive retained when fusing an old-only region, keeping the sources
    of both shores. -/
def sweptRegionRetainedSources (labels : Option ℕ × Option ℕ) (rows : List FoldedVacuumSource)
    (archive : FoldedOwnerSourceArchive) : FoldedOwnerVacuumRow × FoldedOwnerSourceArchive :=
  let toRight := rows.filter (fun row => row.2.2.1 != false)
  let toLeft := rows.filter (fun row => row.2.2.1 != true)
  let right := foldedRetainedSourceProgram.run ((labels.1,toRight),archive)
  let left := foldedRetainedSourceProgram.run ((labels.2,toLeft),right.2)
  ((right.1,left.1),left.2)

attribute [local irreducible] foldedRetainedSourceProgram foldedOppositeSourcesProgram

/-- The gathered sources keep their original ordered lists. Right
then left determines the two fresh addresses when both are needed. -/
def sweptRegionRetainedSourcesProgram :
    Program ((Option ℕ × Option ℕ) × (List FoldedVacuumSource × FoldedOwnerSourceArchive))
      (FoldedOwnerVacuumRow × FoldedOwnerSourceArchive) In sweptRegionRetainedSourcesBits := by
  let keys := projectFirst Labels Rows_sweptRegionRetainedSources
  let rows := (projectFirst Roster Archive).comp (projectSecond Labels Rows_sweptRegionRetainedSources)
  let prior := (projectSecond Roster Archive).comp (projectSecond Labels Rows_sweptRegionRetainedSources)
  let shore (side : Bool) := foldedOppositeSourcesProgram.comp ((constant In boolBitEncoding side).fanout rows)
  let right := foldedRetainedSourceProgram.comp
    ((((projectFirst O O).comp keys).fanout (shore false)).fanout prior)
  let left := foldedRetainedSourceProgram.comp
    ((((projectSecond O O).comp keys).fanout (shore true)).fanout ((projectSecond Key Archive).comp right))
  let slot := projectFirst Key Archive
  exact ((slot.comp right).fanout (slot.comp left)).fanout ((projectSecond Key Archive).comp left)

/-- The retained sources program computes the retained sources. -/
theorem sweptRegionRetainedSourcesProgram_run (labels : Option ℕ × Option ℕ) (rows : List FoldedVacuumSource)
    (archive : FoldedOwnerSourceArchive) :
    sweptRegionRetainedSourcesProgram.run (labels,rows,archive) = sweptRegionRetainedSources labels rows archive := by
  simp only [sweptRegionRetainedSourcesProgram,sweptRegionRetainedSources,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,constant_run,foldedOppositeSourcesProgram_run]

end SymPlGH.Record
