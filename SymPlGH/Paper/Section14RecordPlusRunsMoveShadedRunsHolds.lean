module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPostFinal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLEnd
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergePostRun
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeAbove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedAt
public import SymPlGH.Paper.Section14RecordMoveShadedCornersCases
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedStubsUnread

/-!
# The runs of the diagram go over to the record after the shaded bigon (Lemma 14.9(a), Lemma 14.23)

At a record of the run where the shaded bigon applies, a row of operations that keep the runs of the diagram leads
from the record to the record before the juxtaposition (`Record.sbPreMerge_runs`); the merge carries the runs to the
record after the merge (`Record.sbMerge_plusRunInvW_post`), with the facts of the record before the juxtaposition
(`Record.sbPreMerge_facts`) and the removed crossings in blocks of the merged reading (`SbAt.blocks`); and the normal
forms carry them to the record after the move (`Record.sbPost_plusRunInvW`). So the runs of the diagram go over to
the record after the shaded bigon (`sbRunsPlus_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

set_option maxHeartbeats 1000000 in
/-- **The runs of the diagram go over to the record after the shaded bigon** (Lemma 14.9(a), Lemma 14.23). -/
theorem sbRunsPlus_holds {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit)
    (letters : List ℕ) (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    SbRunsPlus Cat Kt K letters decs PM ops := by
  intro _ _ _ _ _ _ Dt _ _ st r nm d hf hA hF htr hCat hNew hK hWL hOW hRF hcovF hP hFC
  obtain ⟨e, ds, c, e₀, h⟩ := sbAt_of_sbFacts hf hA
  have hI := h.run
  have hsh := h.shape
  have hFS := h.faceShape
  have hfs := h.forms
  have hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d := ⟨h.R₁, h.R₂⟩
  obtain ⟨rs, hch, hl, -, -⟩ :=
    Record.sbPreMerge_runs ops hI hsh hR hfs hFS hCat hNew hK htr hF hRF hcovF hP hFC hWL hOW
  have hpre := plusRunInvW_of_links hP.runs hch
  rw [hl] at hpre
  obtain ⟨tB, tD, htB, htD, hcu, hcrl, hfc, hkX⟩ :=
    Record.sbPreMerge_facts ops hI hsh hR hfs hFS hCat hNew hK htr hF hRF hcovF hP hFC hWL hOW
  have hlen : (r.sbRrE d ops).faces.length = r.faces.length := by
    rw [Record.sbRrE_faces, List.length_map]
  have hwt : (r.sbPreMerge d ops).WellTyped K :=
    wellTyped_congr_wlp (r := r.sbRrE d ops) rfl rfl (Record.sbRrE_wellTyped ops hRF.typed)
  have hblk := h.blocks
  have hpost := Record.sbMerge_plusRunInvW_post r d ops hI hfs hFS hsh hCat hNew hK hP.covered htr (hWL _) (hOW _)
    hwt hcovF hF hRF.backward hlen hblk htB htD hcu hcrl hfc hkX hpre
  have hab := Record.sbMerge_absentAbove r d ops hI hfs hFS hsh hCat hNew hK hP.covered (hWL _) (hOW _) hwt hcovF hF
    hRF.backward hlen hblk
  exact Record.sbPost_plusRunInvW ops hI hsh hFS hCat hNew hK hF hP.covered hRF.backward h.preFaces_pieces
    h.merged_pieces h.preFaces_stubsUnread hab hpost

end SymPlGH.Paper.Section14Record
