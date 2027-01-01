module

public import SymPlGH.Problem.RegionOwnerEntryBits
public import SymPlGH.Problem.Folded.FoldedRegionCutWindowRead

/-!
# Count the archive write on the actual prepared region

The successful preparation identifies the sealed body and the
temporary store after cup births. Atomically publishing the region
uses the same earlier-child check and exact archive bit charge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH

private abbrev N := natBitEncoding
private abbrev Receipt := checkerboardReplayOpenFoldReceiptBits
private abbrev Body := foldedRegionRecipeBodyBits

/-- A successful preparation retains the exact result of sealing
the owner plan on its own numbered cup window. -/
theorem foldedRegionPrepareCutProgram_atResult
    (old : NumberedFoldedReplayOwners) (data : FoldedRegionMeasuredCut)
    (prepared : FoldedRegionPreparedCut) (issued : foldedRegionPrepareCutProgram.run (old,data) = some prepared) :
    let ready := numberedFoldedCupWindowProgram.run (old,data.2.2)
    let plan := foldedRegionOwnerPlanProgram.run (data.1,data.2.1,ready.1.2)
    prepared.1 = ready ∧
      prepared.2.1 = foldedWholeBodyRetiredOwnerNamesProgram.run (data.1.1,old.2) ∧
      prepared.2.2.1 = plan ∧
      foldedRegionRecipeBodyFromPlanProgram.run (FoldedRegionSharedBody.ofRational data.1.1 data.2.1, plan) =
          some prepared.2.2.2 := by
  intro ready plan
  rw [foldedRegionPrepareCutProgram_run] at issued
  obtain ⟨body,sealed,eq⟩ := Option.map_eq_some_iff.mp issued
  rw [← eq]
  exact ⟨rfl,rfl,rfl,sealed⟩

end SymPlGH.Record
