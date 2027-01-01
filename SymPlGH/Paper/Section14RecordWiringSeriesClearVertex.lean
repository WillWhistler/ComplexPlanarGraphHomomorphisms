module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteClear
public import SymPlGH.Paper.Section14RecordWiringSeriesKindsExt
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitInit

/-!
# The clearing of a vertex as a growth of the program and a subdivision (Lemma 14.39 (d))

The clearing of a vertex at `x` (Theorem 14.10, `Clearing`) leaves the record as it is when there is nothing to
clear; otherwise it first writes its program (`Record.clearGrown`, an `Record.ExtOK`) and then subdivides the runs
(`Record.RunSub`, the old nodes being those of the record before the clearing). `clearVertex_parts` states this
under the hypotheses of `plusInv_clearVertex_of`, with the runs of the diagram on the grown record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The clearing of a vertex is a growth of the program followed by a subdivision of the runs** (Lemma 14.39 (d)),
under the hypotheses of `plusInv_clearVertex_of`. -/
theorem clearVertex_parts (htr : Cat.TransColour) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hF : Cat.FlatCat)
    (hK : K.DetachedLocal) {Kt : OpenKit} {letters : List ℕ} {r : Record} {x : ℕ} (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hfs : r.FormsSound K Kt) (hS' : StageInv K letters (r.clearVertex x))
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) :
    r.clearVertex x = r ∨
      (Record.ExtOK Cat K r (r.clearGrown x) ∧ PlusRunInvW Cat K (r.clearGrown x) ∧
        (r.clearVertex x).program = (r.clearGrown x).program ∧
        ∃ (back fwd : WPos → WPos) (bBack bFwd : ℕ → WBlock → WBlock),
          Record.RunSub Cat K (r.clearGrown x) (r.clearVertex x) back fwd bBack bFwd (· < r.program.length)) := by
  cases hdat : r.clearData x with
  | none =>
    left
    unfold Record.clearVertex; rw [hdat]
  | some v =>
    right
    obtain ⟨ρ, ch, gp, ws⟩ := v
    have hfc := (clearGrown_plusCover Cat K hCat hNew hK hS x ⟨hP, hFC⟩).2
    have hB := cvBlockFields_of hCat hNew hK hF hs hS hS' hfs hP.covered (hWL _) (hOW _) hfc hdat
    have hl := hWL r.program
    have hold := hOW r.program
    have hd := hdat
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
    have hpg : (r.clearVertex x).program = (r.clearGrown x).program := by
      rw [hws']; unfold Record.clearGrown; rw [hdat]
    exact ⟨⟨hCat, hNew, hK, hS.growInv, hP.covered, Record.clearGrown_progGrow hS x⟩, hP₀.runs, hpg, _, _, bBack, bFwd,
      hsub⟩

/-- **The nodes of the items of a record lie in its program.** -/
theorem StageInv.itemNode_lt {letters : List ℕ} {r : Record} (hS : StageInv K letters r) {κ p : ℕ}
    (h : (κ, p) ∈ Record.crossingItems r ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r) : p < r.program.length := by
  rcases h with h | ⟨e, h⟩
  · unfold Record.crossingItems at h
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp h
    exact RTree.crossKN_below t (hS.treesBelow t ht) _ hc
  · unfold Record.readoutItems at h
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp h
    exact RTree.readKND_below t (hS.treesBelow t ht) _ hc

/-- **A record acts on the runs in series with itself.** -/
theorem Record.seriesBelow_refl (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    {letters : List ℕ} {r : Record} (hS : StageInv K letters r) (hP : PlusInv Cat K r) {N : ℕ}
    (hN : N ≤ r.program.length) : Record.RunSeriesBelow Cat K N r r := by
  have E : Record.ExtOK Cat K r r :=
    ⟨hCat, hNew, hK, hS.growInv, hP.covered, ⟨⟨[], (List.append_nil _).symm⟩, rfl, rfl, rfl, rfl, rfl⟩⟩
  exact E.seriesBelow (Record.keyNode_of_nodup hS.keysNodup) hP.runs hN

/-- **The clearing of a vertex acts on the runs in series** (Lemma 14.39 (b), (d)), below any bound up to the length
of the program, under the hypotheses of `plusInv_clearVertex_of`; it writes its program after the one before. -/
theorem clearVertex_seriesBelow (htr : Cat.TransColour) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hF : Cat.FlatCat)
    (hK : K.DetachedLocal) {Kt : OpenKit} {letters : List ℕ} {r : Record} {x : ℕ} (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hfs : r.FormsSound K Kt) (hS' : StageInv K letters (r.clearVertex x))
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) {N : ℕ} (hN : N ≤ r.program.length) :
    r.program <+: (r.clearVertex x).program ∧ Record.RunSeriesBelow Cat K N r (r.clearVertex x) := by
  rcases clearVertex_parts Cat K htr hWL hOW hCat hNew hF hK hs hS hfs hS' hP hFC with
    e | ⟨E, hW₀, hpg, back, fwd, bBack, bFwd, hsub⟩
  · rw [e]
    exact ⟨List.prefix_refl _, Record.seriesBelow_refl Cat K hCat hNew hK hS hP hN⟩
  · have hW' := (plusInv_clearVertex_of Cat K htr hWL hOW hCat hNew hF hK hs hS hfs hS' hP hFC).runs
    have hpre : r.program <+: (r.clearGrown x).program := E.prefix
    have hle := hpre.length_le
    refine ⟨by rw [hpg]; exact hpre, (E.seriesBelow (Record.keyNode_of_nodup hS.keysNodup) hP.runs hN).trans ?_⟩
    exact hsub.seriesBelow (Record.keyNode_of_nodup hS'.keysNodup) (fun h => hS'.itemNode_lt K h) hW'
      (fun q hq => by omega) (by omega) (by rw [hpg]; omega)

end SymPlGH.Paper.Section14Record
