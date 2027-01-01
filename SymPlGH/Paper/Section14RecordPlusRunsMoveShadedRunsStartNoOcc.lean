module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsHead
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsNoOcc

/-!
# The nodes of the move are unused at the start of the row (Lemma 14.40)

At the start of the row of the runs of the shaded bigon the contents are those of the record before the move,
renamed into the program of the move; so the nodes written by the move occur in no content and in no side
(`Record.sbRrE_noOcc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Start

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

/-- **The nodes written by the move are unused at the start of the row.** -/
theorem Record.sbRrE_noOcc (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hRF : RunInv K (r.sbF d ops)) (hP : PlusInv Cat K r) (hfs : r.FormsSound K Kt) :
    Record.NoOcc Cat K (r.sbRrE d ops) r.program.length (r.sbF d ops).program.length := by
  have hgrow : Record.ProgGrow r (r.sbR d ops) := by
    obtain ⟨⟨m, hm⟩, -⟩ := Record.sb_extends hI d
    obtain ⟨c, hc, -⟩ := sbF_program r d ops
    exact ⟨⟨m ++ c, by show (r.sbF d ops).program = _; rw [hc, hm, List.append_assoc]⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.sbR d ops) := ⟨hCat, hNew, hK, hI.growInv, hP.covered, hgrow⟩
  have hRI := Record.sbRr_rerootItems hI h ops
  have hEr : r.Extends (r.sbF d ops) := Record.sb_extends_sbF (Cat := Cat) ops hI hfs hFS
  have hEs : r.Extends (r.sbRrE d ops) := ⟨hEr.program, hEr.exprs⟩
  have hfl : 0 < r.faces.length := by have := hFS.i₁_lt; omega
  have hcon : ∀ f, Record.faceContent (r.sbRrE d ops) f = Record.faceContent r f := by
    intro f
    rw [Record.sbRrE_faceContent]
    unfold Record.faceContent
    rw [hRI.face_getD]
    rfl
  have hlt : ∀ f, Record.faceContent r f < r.exprs.length := by
    intro f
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
  have htE : (r.sbRrE d ops).trees = (r.sbRr d ops).trees := by
    unfold Record.trees; rw [Record.sbRrE_vertexTrees, Record.sbRrE_stretches]; rfl
  refine Record.noOcc_of_ext E hF hRF.backward (s := r.sbRrE d ops) rfl (fun f => ?_) (fun x hx => ?_)
    (fun x hx => ?_)
  · rw [hcon f]
    exact nodeTagged_extend hCat hK hI hP.covered hEs (hlt f)
  · have hx' : x ∈ Record.crossingItems (r.sbRr d ops) := by
      unfold Record.crossingItems at hx ⊢; rw [htE] at hx; exact hx
    obtain ⟨⟨y₁, y₂⟩, hy, -, rfl⟩ := hRI.cross_of' hx'
    exact crossNode_lt_core hI.toCore hy
  · have hx' : x ∈ Record.readoutItems (r.sbRr d ops) := by
      unfold Record.readoutItems at hx ⊢; rw [htE] at hx; exact hx
    obtain ⟨⟨y₁, y₂, y₃⟩, hy, -, rfl⟩ := hRI.read_of' hx'
    exact readNode_lt_core hI.toCore hy

end Start

end SymPlGH.Paper.Section14Record
