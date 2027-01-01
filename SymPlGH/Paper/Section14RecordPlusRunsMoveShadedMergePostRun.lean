module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeShared

/-!
# The merge of the shaded bigon keeps the runs of the diagram (Lemma 14.9(a), proof of Lemma 14.23)

From the record before the juxtaposition (`Record.sbPreMerge`) to the record after the merge
(`Record.sbPostMerge`), the runs of the diagram go over (`Record.sbMerge_plusRunInvW_post`): the merged face of the
record after the merge holds the merged content and reads the merged reading without the removed crossings, its
other faces are those away from the bigon (`Record.sbPhi_facts`, `Record.sbPost_tag_slots`), the keys kept by the
merge keep their crossings, readout leaves and side letters (`Record.sbPost_sideAgree`), the removed crossings are
gone (`Record.sbPostMerge_gone`), the legs and the shared leaves stay (`Record.sbPost_legs`, `Record.sbPost_shared`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

set_option hygiene false in
local notation "XS" => Record.sbPreMerge r d ops

/-- **The merge of the shaded bigon keeps the runs of the diagram** (see the head of the file). -/
theorem Record.sbMerge_plusRunInvW_post (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (h : SBShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hcovr : Record.Covered Cat K r) (htr : Cat.TransColour)
    (hWL : Cat.WordsListed (XS).program) (hOW : Cat.OldWords (XS).program)
    (hwt : (XS).WellTyped K) (hcov : (XS).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (XS).program)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    {tB tD : List Item} (htB : Record.FaceTrack K (XS) (r.sbI₂ d) (r.sbRead₂ d) tB)
    (htD : Record.FaceTrack K (XS) (r.sbI₁ d) (r.sbRead₁ d) tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (XS) → (κ, p') ∈ Record.crossingItems (XS) → p = p')
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → p < (XS).program.length)
    (hfc : FaceCover Cat K (XS)) (hkX : ((XS).allItems.map RItem.vacPair).Nodup)
    (hr : PlusRunInvW Cat K (XS)) : PlusRunInvW Cat K (r.sbPostMerge d ops) := by
  have F := Record.sbPhi_facts ops hFS hlen
  have TS := Record.sbPost_tag_slots (Cat := Cat) (K := K) ops hI h
  have hRc : Record.faceContent (r.sbPostMerge d ops) (r.sbMF d) = (r.sbPipe d ops).contentOf 0 := by
    unfold Record.faceContent
    rw [show (r.sbPostMerge d ops).faces.getD (r.sbMF d) ([], [], 0) = r.sbPostFace d ops from
      Record.sbPostFaces_mF r d ops]
    rfl
  have hRread : Record.faceReading ((r.sbPostMerge d ops).faces.getD (r.sbMF d) ([], [], 0)) =
      stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d) := by
    rw [show (r.sbPostMerge d ops).faces.getD (r.sbMF d) ([], [], 0) = r.sbPostFace d ops from
      Record.sbPostFaces_mF r d ops]
    simp [Record.faceReading, Record.sbPostFace]
  exact Record.sbMerge_plusRunInvW_pre r d ops hI hfs hFS h hCat hNew hK hcovr htr hWL hOW hwt hcov hF hB hlen hblk htB htD hcu hcrl hfc hkX rfl rfl (Record.sbMF_lt r d ops) hRc hRread (Record.sbPost_sideAgree hI h ops) F.1 F.2.1 F.2.2.1 F.2.2.2.1 F.2.2.2.2 TS.1 TS.2 (Record.sbPostMerge_gone ops hI h) (Record.sbPost_legs ops) (fun q _ _ => Record.sbPost_shared (Cat := Cat) ops hI h hFS hlen hblk hfs q) hr

end SymPlGH.Paper.Section14Record
