module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexSideOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccHub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexRunSub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexContentChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccsSup
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexGrow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveSub
public import SymPlGH.Paper.Section14RecordPlusRunInv

/-!
# The clearing of a vertex keeps the runs (Theorem 14.10, Lemma 14.23)

The clearing at `x` is a subdivision of the runs of the record with the program of the clearing written first
(`clearVertex_runSub_of`), so it keeps the runs of the diagram (`plusRunInvW_clearVertex`): the faces are aligned and
their cups read through the clearing, the occurrences of the old nodes go forward and back letter by letter
(`cvLetterOccs`, from the chains of the contents and the items carrying the occurrences of their atoms), and the
occurrences of the new nodes lie on chains of steps (`cvNewOccs`). With the stored forms and the cover of the faces,
the clearing keeps the invariant of the expansion (`plusInv_clearVertex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

section Hub

variable {Kt : OpenKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram}

/-- **The clearing of a vertex keeps the runs of the diagram**, given the chains of the old nodes through it. -/
theorem plusRunInvW_clearVertex (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hF : Cat.FlatCat)
    (hK : K.DetachedLocal) (hs : ClearSpot r x) (hS : StageInv K letters r) (hfs : r.FormsSound K Kt)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hP : PlusInv Cat K r)
    (hFC : FaceCover Cat K r) (hd : r.clearData x = some (ρ, ch, gp, ws))
    (hS' : StageInv K letters (r.clearVertex x)) (hB : CvBlockFields Cat K r x) :
    PlusRunInvW Cat K (r.clearVertex x) := by
  have hcov := hP.covered
  obtain ⟨hP₀, hfc⟩ := clearGrown_plusCover Cat K hCat hNew hK hS x ⟨hP, hFC⟩
  have hws' := Record.clearVertex_program hd
  have hlt : ∀ q < r.program.length, q < (r.clearVertex x).program.length := by
    intro q hq
    obtain ⟨m, hm, -⟩ := clearData_cdExt hs.hub_lt hd
    rw [hws', hm]; simp; omega
  have hO : HubOccs Cat r x ws := fun _ _ h _ hq kd => hubTok_occs Cat K hF hs hS hd h hq kd
  have hCO : HubCupOccs Cat r x ws := fun _ htk _ ha _ _ hc _ hq kd =>
    hubTok_cup_occs Cat K hF hs hS hd htk ha hc hq kd
  have hSup := hubTok_occsSup Cat K hF hs hS hd
  have hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f := fun f hf =>
    clearFaceAlign_of hCat hK hs hS hfs hcov hl hold hfc hd hf
  have hCR := clearCupRead_of hCat hK hs hS hfs hcov hl hold hfc hd
  have hCC := clearContentChains_of hCat hNew hK hs hS hfs hcov hl hold hfc hd
  have hCup := clearCupChains_of hCat hK hs hS hfs hcov hl hold hfc hd
  have hL : CvLetterOccs Cat K r x ws := by
    refine cvLetterOccs Cat K hs hS hd hO hCO hS' hAlign ?_
    intro f hf q hq hpos B hBq hleaf
    obtain ⟨B', hB', hlk, hcase⟩ := hCC f hf q (hlt q hq) (fun _ => hpos)
      (clearSideHalves Cat K hs hS hd hS' hSup (hlt q hq))
      (clearSideOlds Cat K hs hS hd hS' hSup (hlt q hq) f) B hBq hleaf
    rcases hcase with ⟨κ, c, off, rev, rfl⟩ | ⟨X, rfl, hX⟩
    · exact .inl ⟨κ, c, off, rev, hB', hlk⟩
    · exact .inr ⟨X, hX, hB', hlk⟩
  have hN : CvNewOccs Cat K r x := by
    refine cvNewOccs Cat K hs hS hd hF hS' hSup hCup ?_
    intro f hf q hq₀ hq B hBq
    have hq' : q < (r.clearVertex x).program.length := by rw [hws']; exact hq
    exact clearContentChains_new hCat hNew hK hs hS hfs hcov hl hold hfc hd hf hq₀ hq
      (clearSideHalves Cat K hs hS hd hS' hSup hq') (clearSideOlds Cat K hs hS hd hS' hSup hq' f) B hBq
  obtain ⟨bBack, bFwd, hsub⟩ :=
    clearVertex_runSub_of Cat K hs hS hd hS' hCR hAlign hP₀.runs hL hB hN
  exact plusRunInvW_of_runSub hsub hP₀.runs

/-- **The clearing of a vertex keeps the invariant of the expansion**: the runs of the diagram, the nodes covered by
the catalogue, and the runs of the stored forms. -/
theorem plusInv_clearVertex (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hF : Cat.FlatCat)
    (hK : K.DetachedLocal) (hs : ClearSpot r x) (hS : StageInv K letters r) (hfs : r.FormsSound K Kt)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hP : PlusInv Cat K r)
    (hFC : FaceCover Cat K r) (hd : r.clearData x = some (ρ, ch, gp, ws))
    (hS' : StageInv K letters (r.clearVertex x)) (hB : CvBlockFields Cat K r x)
    (hForms : PlusRunInvW Cat K (r.clearVertex x) → Record.FormsRun Cat K (r.clearVertex x)) :
    PlusInv Cat K (r.clearVertex x) := by
  have hR' := plusRunInvW_clearVertex Cat K hCat hNew hF hK hs hS hfs hl hold hP hFC hd hS' hB
  exact ⟨hR', clearVertex_covered Cat K hCat hK hS hP.covered x, hForms hR'⟩

end Hub

end SymPlGH.Paper.Section14Record
