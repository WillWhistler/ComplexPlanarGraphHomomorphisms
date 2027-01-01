module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapRot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedReroot
public import SymPlGH.Paper.Section14RecordPlusRunsGrowSame
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverReroot
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverGrow

/-!
# The runs of the shaded bigon: the head of the row (Lemma 14.39(d))

The row of the runs of the shaded bigon starts at the record `r` before the move: the program grows to that of the
move (`Record.sbR`, `Record.ExtOK`), the two vertex trees are re-rooted (`Record.sbRr`, `Record.RerootItems`), and the
expressions grow to those of the move (`Record.sbRrE`, `Record.sameDiagram_grow`). Along the head the faces stay
covered, and the record `Record.sbRrE` has the facts of the row (`Record.sbHead_links`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Head

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

theorem Record.sbRr_program : (r.sbRr d ops).program = (r.sbF d ops).program := rfl
theorem Record.sbRr_exprs : (r.sbRr d ops).exprs = r.exprs := rfl
theorem Record.sbRrE_program' : (r.sbRrE d ops).program = (r.sbRr d ops).program := rfl
theorem Record.sbRrE_faceContent (f : ℕ) :
    Record.faceContent (r.sbRrE d ops) f = Record.faceContent (r.sbRr d ops) f := rfl

set_option maxHeartbeats 1000000 in
/-- **The head of the row of the runs of the shaded bigon**: from the record before the move to the record after the
re-rooting with the program and the expressions of the move, keeping the runs of the diagram; the last record has the
facts of the row. -/
theorem Record.sbHead_links (hI : RunInv K r) (h : SBShape r d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops))
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) :
    List.IsChain (Record.RunLink Cat K) [r, r.sbR d ops, r.sbRr d ops, r.sbRrE d ops] ∧
      Record.WrapFacts Cat K (r.sbRrE d ops) := by
  -- the growth of the program
  have hgrow : Record.ProgGrow r (r.sbR d ops) := by
    obtain ⟨⟨m, hm⟩, -⟩ := Record.sb_extends hI d
    obtain ⟨c, hc, -⟩ := sbF_program r d ops
    exact ⟨⟨m ++ c, by show (r.sbF d ops).program = _; rw [hc, hm, List.append_assoc]⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.sbR d ops) := ⟨hCat, hNew, hK, hI.growInv, hP.covered, hgrow⟩
  have hPR : PlusInv Cat K (r.sbR d ops) := plusInv_extend Cat K hCat hNew hK hI.growInv hgrow hP
  have hFR : FaceCover Cat K (r.sbR d ops) := faceCover_extend hCat hNew hK hI.growInv hgrow hP hFC
  -- the re-rooting
  have hRI := Record.sbRr_rerootItems hI h ops
  have hPRr : PlusInv Cat K (r.sbRr d ops) := plusInv_reroot Cat K hRI hPR
  have hFRr : FaceCover Cat K (r.sbRr d ops) := faceCover_reroot hRI hFR
  -- the growth of the expressions
  have hEr : r.Extends (r.sbF d ops) := Record.sb_extends_sbF (Cat := Cat) ops hI hfs hFS
  obtain ⟨new, hnew⟩ := hEr.exprs
  obtain ⟨more, hmore⟩ := hEr.program
  have hErr : r.Extends (r.sbRr d ops) := ⟨⟨more, hmore⟩, ⟨[], (List.append_nil r.exprs).symm⟩⟩
  have hTrr : (r.sbRr d ops).WellTyped K :=
    wellTyped_extend ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩ hErr
      (fun i h₁ h₂ => absurd h₂ (by show ¬ i < r.exprs.length; omega))
  have hbelow : ∀ e ∈ (r.sbRr d ops).exprs, e.NodesBelow (r.sbRr d ops).program.length := fun e he =>
    ENode.nodesBelow_mono (by show r.program.length ≤ (r.sbF d ops).program.length; rw [hmore]; simp)
      e (hI.exprsBelow e he)
  have hfl : 0 < r.faces.length := by have := hFS.i₁_lt; omega
  have hlt : ∀ f, Record.faceContent (r.sbRr d ops) f < (r.sbRr d ops).exprs.length := by
    intro f
    have e : Record.faceContent (r.sbRr d ops) f = Record.faceContent r f := by
      unfold Record.faceContent
      rw [hRI.face_getD]
      rfl
    rw [e]
    show Record.faceContent r f < r.exprs.length
    by_cases hf : f < r.faces.length
    · obtain ⟨its, hl, -⟩ := hI.contentItems _ (List.getElem_mem hf)
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_getElem _ _ hf]; exact this
    · obtain ⟨its, hl, -⟩ := hI.contentItems _ (List.getElem_mem hfl)
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_default _ _ (by omega)]
      show 0 < _; omega
  have hSD : Record.SameDiagram Cat K (r.sbRr d ops) (r.sbRrE d ops) :=
    Record.sameDiagram_grow htr hCat hK hRF.backward hTrr hbelow hI.exprBackward hPRr.covered rfl
      (by show (r.sbF d ops).exprs = r.exprs ++ new; exact hnew) rfl rfl rfl hlt
  have hlegs : ∀ f, (r.sbRrE d ops).exprLegs K (Record.faceContent (r.sbRrE d ops) f) =
      (r.sbRr d ops).exprLegs K (Record.faceContent (r.sbRr d ops) f) := by
    intro f
    have hE2 : (r.sbRr d ops).Extends (r.sbRrE d ops) :=
      ⟨⟨[], by rw [List.append_nil, Record.sbRrE_program']⟩,
        ⟨new, by rw [Record.sbRrE_exprs, Record.sbRr_exprs]; exact hnew⟩⟩
    have hBrr : Backward (r.sbRr d ops).program := by rw [Record.sbRr_program]; exact hRF.backward
    have key := exprLegs_extend (K := K) (r := r.sbRr d ops) (r' := r.sbRrE d ops) hK hE2 hBrr hbelow
      (itemsOn_of_wellTyped hTrr) (Record.faceContent (r.sbRr d ops) f) (hlt f)
    rw [Record.sbRrE_faceContent]
    exact key
  have hFE : FaceCover Cat K (r.sbRrE d ops) := hSD.face_cover hlegs hFRr
  refine ⟨.cons_cons (Record.RunLink.extend E) (.cons_cons (Record.RunLink.reroot hRI)
    (.cons_cons (Record.RunLink.same hSD) (.singleton _))), ?_⟩
  -- the facts of the row
  refine ⟨hRF.backward, hRF.exprsBelow, Record.sbRrE_wellTyped ops hRF.typed, hcovF, fun f hf => ?_, ?_, ?_, ?_, hFE⟩
  · rw [Record.sbRrE_faces, List.length_map] at hf
    obtain ⟨ta, ht⟩ := Record.sbRrE_track (Cat := Cat) ops hI h hfs hFS hf hK
    refine ⟨ta, ht.legs, ?_⟩
    rw [ht.reading]; exact ht.words
  · unfold Record.allItems
    rw [Record.sbRrE_faces, List.flatMap_map]
    have e : (r.faces.flatMap fun f => (f.2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d)))).flatten) =
        r.allItems.map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
      unfold Record.allItems
      rw [List.map_flatMap]
      refine List.flatMap_congr fun f _ => ?_
      rw [List.map_flatten]
    rw [e, List.map_map]
    have hnd := hI.keyed.1
    refine (hnd.of_map _).map_on fun a ha b hb e => ?_
    exact List.inj_on_of_nodup_map hnd ha hb
      (relabel_vacPair_inj (key_lt_of_allItems' ha) (key_lt_of_allItems' hb) e)
  · intro κ p hc
    have hc' : (κ, p) ∈ Record.crossingItems (r.sbRr d ops) := hc
    obtain ⟨y, hy, e⟩ := (hRI.crossings _).mp hc'
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact lt_of_lt_of_le (crossNode_lt_core hI.toCore hy)
      (by show r.program.length ≤ (r.sbF d ops).program.length; rw [hmore]; simp)
  · intro κ p e hc
    have hc' : (κ, p, e) ∈ Record.readoutItems (r.sbRr d ops) := hc
    obtain ⟨⟨y₁, y₂, y₃⟩, hy, e'⟩ := (hRI.readouts _).mp hc'
    simp only [Prod.mk.injEq] at e'
    obtain ⟨-, rfl, rfl⟩ := e'
    exact lt_of_lt_of_le (readNode_lt_core hI.toCore hy)
      (by show r.program.length ≤ (r.sbF d ops).program.length; rw [hmore]; simp)

end Head

end SymPlGH.Paper.Section14Record
