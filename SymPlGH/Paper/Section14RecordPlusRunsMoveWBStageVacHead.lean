module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapRot
public import SymPlGH.Paper.Section14RecordPlusRunsGrowSame
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverGrow
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvStage
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvInputs

/-!
# The head of the row of the runs of a stage of the unshaded bigon (Lemma 14.40)

A stage of the unshaded bigon appends nodes to the program and to the expressions of a record `r` and gives the record
`F`. Its row of the runs starts with the record that has the program of `F` (a growth of the program) and then the
record with the program and the expressions of `F` and the trees and faces of `r` (a growth of the expressions,
the diagram staying): `Record.stageHead_links`. The last record has the facts of the row (`Record.WrapFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The record `r` with the program of `F`. -/
def Record.withProgOf (r F : Record) : Record := { r with program := F.program }

/-- The record `r` with the program and the expressions of `F`. -/
def Record.withPEOf (r F : Record) : Record := { r with program := F.program, exprs := F.exprs }

theorem Record.withPEOf_faceContent (r F : Record) (f : ℕ) : Record.faceContent (r.withPEOf F) f = Record.faceContent r f :=
  rfl

theorem stageInv_faceContent_lt {letters : List ℕ} {r : Record} (hS : StageInv K letters r) (f : ℕ) :
    Record.faceContent r f < r.exprs.length ∨ r.faces = [] := by
  by_cases hf : f < r.faces.length
  · obtain ⟨its, hl, -⟩ := hS.contentItems _ (List.getElem_mem hf)
    left
    show (r.faces.getD f ([], [], 0)).2.2 < _
    rw [List.getD_eq_getElem _ _ hf]; exact Record.exprLegs_lt hl
  · by_cases h0 : r.faces = []
    · exact .inr h0
    · left
      have hfl : 0 < r.faces.length := List.length_pos_of_ne_nil h0
      obtain ⟨its, hl, -⟩ := hS.contentItems _ (List.getElem_mem hfl)
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_default _ _ (by omega)]
      show 0 < _; omega

/-- **The head of the row of the runs of a stage**: from `r` to the record with the program and the expressions of
the record `F` after the stage, keeping the runs of the diagram; the last record has the facts of the row. -/
theorem Record.stageHead_links {letters : List ℕ} {r F : Record} (hS : StageInv K letters r)
    (hE : r.Extends F) (hSF : StageInv K letters F) (hcovF : Record.Covered Cat K F)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hne : r.faces ≠ []) :
    List.IsChain (Record.RunLink Cat K) [r, r.withProgOf F, r.withPEOf F] ∧
      Record.WrapFacts Cat K (r.withPEOf F) := by
  obtain ⟨more, hmore⟩ := hE.program
  obtain ⟨new, hnew⟩ := hE.exprs
  have hgrow : Record.ProgGrow r (r.withProgOf F) := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.withProgOf F) := ⟨hCat, hNew, hK, hS.growInv, hP.covered, hgrow⟩
  have hPR : PlusInv Cat K (r.withProgOf F) := plusInv_extend Cat K hCat hNew hK hS.growInv hgrow hP
  have hFR : FaceCover Cat K (r.withProgOf F) := faceCover_extend hCat hNew hK hS.growInv hgrow hP hFC
  have hEr : r.Extends (r.withProgOf F) := ⟨⟨more, hmore⟩, ⟨[], (List.append_nil r.exprs).symm⟩⟩
  have hTr : (r.withProgOf F).WellTyped K :=
    wellTyped_extend ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩ hEr
      (fun i h₁ h₂ => absurd h₂ (by show ¬ i < r.exprs.length; omega))
  have hle : r.program.length ≤ F.program.length := by rw [hmore, List.length_append]; omega
  have hbelow : ∀ e ∈ (r.withProgOf F).exprs, e.NodesBelow (r.withProgOf F).program.length := fun e he =>
    ENode.nodesBelow_mono hle e (hS.exprsBelow e he)
  have hlt : ∀ f, Record.faceContent (r.withProgOf F) f < (r.withProgOf F).exprs.length := by
    intro f
    rcases stageInv_faceContent_lt hS f with h | h
    · exact h
    · exact absurd h hne
  have hSD : Record.SameDiagram Cat K (r.withProgOf F) (r.withPEOf F) :=
    Record.sameDiagram_grow htr hCat hK (by show Backward F.program; exact hSF.backward) hTr hbelow
      hS.exprBackward hPR.covered rfl (by show F.exprs = r.exprs ++ new; exact hnew) rfl rfl rfl hlt
  have hE2 : (r.withProgOf F).Extends (r.withPEOf F) := ⟨⟨[], (List.append_nil _).symm⟩, ⟨new, hnew⟩⟩
  have hlegs : ∀ f, (r.withPEOf F).exprLegs K (Record.faceContent (r.withPEOf F) f) =
      (r.withProgOf F).exprLegs K (Record.faceContent (r.withProgOf F) f) := fun f =>
    exprLegs_extend (K := K) hK hE2 (by show Backward F.program; exact hSF.backward) hbelow
      (itemsOn_of_wellTyped hTr) _ (hlt f)
  have hFE : FaceCover Cat K (r.withPEOf F) := hSD.face_cover hlegs hFR
  have hEs : r.Extends (r.withPEOf F) := ⟨⟨more, hmore⟩, ⟨new, hnew⟩⟩
  have hiw : ∀ it ∈ r.allItems, (r.withPEOf F).itemWord it = r.itemWord it := fun it hit =>
    WBVisitKeys.itemWord_extend (s := r) (s' := r.withPEOf F) rfl hmore (vac_item_node_lt hS hit)
  refine ⟨.cons_cons (Record.RunLink.extend E) (.cons_cons (Record.RunLink.same hSD) (.singleton _)), ?_⟩
  refine ⟨hSF.backward, hSF.exprsBelow, wellTyped_congr_wlp rfl rfl hSF.typed, hcovF, fun f hf => ?_, ?_, ?_, ?_, hFE⟩
  · set g := r.faces.getD f ([], [], 0) with hg
    have hf' : f < r.faces.length := hf
    have hm : g ∈ r.faces := by rw [hg, List.getD_eq_getElem _ _ hf']; exact List.getElem_mem _
    obtain ⟨its, hl, -⟩ := hS.contentItems g hm
    have hc : g.2.2 < r.exprs.length := Record.exprLegs_lt hl
    obtain ⟨src, tgt, hlg, -, ht, hon⟩ := hS.typed g.2.2 hc
    rw [hl] at hlg
    cases hlg
    refine ⟨its.flatten, ?_, ?_⟩
    · rw [Record.withPEOf_faceContent]
      exact (exprLegs_extend hK hEs hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hc).trans hl
    · show itemsWord F.program its.flatten = (Record.faceReading g).flatMap (r.withPEOf F).itemWord
      rw [hmore, itemsWord_append_prog _ _ _ (fun it hit => hon it (by simpa using hit)), ht, hS.contentWord g hm]
      refine List.flatMap_congr fun it hit => (hiw it ?_).symm
      exact List.mem_flatMap.mpr ⟨g, hm, (faceReading_mem_iff _ _).mp hit⟩
  · exact hS.keyed.1
  · intro κ p hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    exact lt_of_lt_of_le (RTree.crossKN_below t (hS.treesBelow t ht) _ hct) hle
  · intro κ p d hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    exact lt_of_lt_of_le (RTree.readKND_below t (hS.treesBelow t ht) _ hct) hle

end SymPlGH.Paper.Section14Record
