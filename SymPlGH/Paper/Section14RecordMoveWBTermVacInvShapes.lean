module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvCounts

/-!
# The unshaded bigon on records: the shapes after the vacuum step (Theorem 14.10, `The content`)

With the naming `vacNm` and the stack `psY ++ [([M], [a₁], [a₂])]` of `Q`: the tree of `d` keeps its stack `psX`
(`vacFull_stackX`); the tree of `φ d` has the joined crossing above `kb`, by a node reading `M` followed by the word of
`psY`, with its sides `stackA psY a₁` and `a₂ stackB psY` (`vacFull_stackY`, `vacFull_visitShape`); the disk reads the
first sides of `psX`, of `psY` and `a₁`, and its content is the emitted vector, on the old target followed by `M^∨`
(`vacFull_diskUnrotated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The program and the expressions grow at the end -/

theorem Record.Extends.vacRefl (r : Record) : r.Extends r := ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem Record.Extends.vacTrans {r r' r'' : Record} (h : r.Extends r') (h' : r'.Extends r'') : r.Extends r'' :=
  ⟨by obtain ⟨a, ha⟩ := h.program; obtain ⟨b, hb⟩ := h'.program; exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩,
    by obtain ⟨a, ha⟩ := h.exprs; obtain ⟨b, hb⟩ := h'.exprs; exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩⟩

section Ext

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem vacExt_setContent (r : Record) (fi c : ℕ) : r.Extends (r.vacSetContent fi c) := ⟨⟨[], by simp [Record.vacSetContent]⟩, ⟨[], by simp [Record.vacSetContent]⟩⟩

theorem vacExt_setForm (r : Record) (c : ℕ) (g : BVForm) : r.Extends (r.vacSetForm c g) := ⟨⟨[], by simp [Record.vacSetForm]⟩, ⟨[], by simp [Record.vacSetForm]⟩⟩

theorem vacExt_pushExpr (r : Record) (e : ENode) : r.Extends (r.pushExpr e) := ⟨⟨[], by simp [Record.pushExpr]⟩, ⟨[e], rfl⟩⟩

theorem vacExt_rotStep (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    rf.1.Extends (vacRotStep ops r₀ Y rf).1 := by
  unfold vacRotStep
  split
  · exact Record.Extends.vacRefl _
  · exact (vacPushWords_extends _ _).vacTrans (pushExprs_extends _ _)

theorem vacExt_juxtStep (ops : KitFormOps K Kt letters bank Gen) (N pA : ℕ) (rf : Record × BVForm) :
    rf.1.Extends (vacJuxtStep ops N pA rf).1 :=
  (((pushExprs_extends _ _).vacTrans (vacPushWords_extends _ _)).vacTrans (vacExt_pushExpr _ _)).vacTrans (pushExprs_extends _ _)

theorem vacExt_beyondStep (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (N pA fj : ℕ) (fm : BVForm)
    (Y₁ Y₂ : List RItem) (r : Record) : r.Extends (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) :=
  ((((vacExt_rotStep ops r₀ Y₁ (r, fm)).vacTrans (vacExt_juxtStep ops N pA _)).vacTrans (vacExt_rotStep ops r₀ Y₂ _)).vacTrans
    (vacExt_setContent _ _ _)).vacTrans (vacExt_setForm _ _ _)

/-- The disk step writes its letters and the nodes of the emitted vector at the end. -/
theorem vacDiskStep_parts (ops : KitFormOps K Kt letters bank Gen) (uTag pA fi : ℕ) (fm : BVForm) (r : Record) :
    (vacDiskStep ops uTag pA fi fm r).program =
        r.program ++ ([.dual pA] ++ fm.right.toList.map fun b => .letter (K.wire b).1 (K.wire b).2) ∧
      (vacDiskStep ops uTag pA fi fm r).exprs =
        r.exprs ++ vacDiskNodes ops uTag r.exprs.length fm.map pA r.program.length (r.program.length + 1) fm.right ∧
      (vacDiskStep ops uTag pA fi fm r).faces =
        r.faces.modify fi (fun f => (f.1, f.2.1, vacDiskNode r.exprs.length fm.right)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.pushExprs_program, Record.pushExprs_exprs,
      Record.pushExprs_faces, Record.vacPushWords]

/-- **The record after the vacuum step extends the disk step.** -/
theorem vacFull_ext_disk (ops : KitFormOps K Kt letters bank Gen) {r : Record} {i N : ℕ} {fm : BVForm}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N) :
    (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))).Extends
      (r.vacFull ops i) := by
  unfold Record.vacFull
  simp only [hfm, hL]
  split
  · exact Record.Extends.vacRefl _
  · exact vacExt_beyondStep ops _ _ _ _ _ _ _ _

/-- **The content of the disk after the vacuum step is the emitted vector.** -/
theorem vacFull_disk_content (ops : KitFormOps K Kt letters bank Gen) {r : Record} {i N : ℕ} {fm : BVForm}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfi : r.vacFaceIdx i < r.faces.length) (hne : r.vacFaceIdx i ≠ r.vacFaceIdx (r.graph.vacKb i)) :
    ((r.vacFull ops i).faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = vacDiskNode r.exprs.length fm.right := by
  have hl₁ : (r.vacTrees i (K.wire N)).faces.length = r.faces.length := by
    simp only [Record.vacTrees]; split <;> simp
  have h₂ := (vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))).2.2
  have hd : ((vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))).faces.getD
      (r.vacFaceIdx i) ([], [], 0)).2.2 = vacDiskNode r.exprs.length fm.right := by
    rw [h₂, getD_modify_lt _ _ _ _ _ (by rw [hl₁]; exact hfi), if_pos rfl]; rfl
  unfold Record.vacFull
  simp only [hfm, hL]
  split
  · exact hd
  · next fm₂ _ =>
    unfold vacBeyondStep
    simp only [Record.vacSetForm, Record.vacSetContent]
    obtain ⟨p₁, -, -⟩ := vacRotStep_parts ops r (r.vacSplit i (K.wire N)).1
      (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N)), fm₂)
    obtain ⟨p₂, -, -⟩ := vacJuxtStep_parts ops N r.program.length (vacRotStep ops r (r.vacSplit i (K.wire N)).1
      (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N)), fm₂))
    obtain ⟨p₃, -, -⟩ := vacRotStep_parts ops r (r.vacSplit i (K.wire N)).2 (vacJuxtStep ops N r.program.length
      (vacRotStep ops r (r.vacSplit i (K.wire N)).1
        (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N)), fm₂)))
    have hlen : (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))).faces.length =
        r.faces.length := by rw [h₂, List.length_modify, hl₁]
    rw [p₃, p₂, p₁, getD_modify_lt _ _ _ _ _ (by rw [hlen]; exact hfi), if_neg hne.symm]
    exact hd

end Ext

/-! ## The shapes -/

section Shapes

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

theorem crossWord_append_vi (ws more : WordProgram) {p : ℕ} (hp : p < ws.length) (inv : Bool) :
    crossWord (ws ++ more) p inv = crossWord ws p inv := by
  unfold crossWord; rw [WordProgram.word_append _ _ hp]

theorem vacNode_lt (n : ℕ) (M : Letter) (cr : Option (ℕ × ℕ × Bool)) : vacNode n cr < n + (vacNodes n M cr).length := by
  rcases cr with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNode, vacNodes]

theorem wbTreeAt_split {P Q : List (ℕ × RTree)} {φ x : ℕ} (hP : ∀ w ∈ P, w.1 ≠ φ) (hQ : ∀ w ∈ Q, w.1 ≠ φ)
    (A B : RTree) (hx : x ≠ φ) :
    ((P ++ (φ, A) :: Q).find? fun w => decide (w.1 = x)) = ((P ++ (φ, B) :: Q).find? fun w => decide (w.1 = x)) := by
  rw [List.find?_append, List.find?_append, List.find?_cons, List.find?_cons]
  simp [hx.symm]

/-- The tree of a root other than `φ i` is kept. -/
theorem vacFull_wbTreeAt_other (C : VacCtx K letters r i kb kz ps) {r' : Record} (M : Letter)
    (hv : r'.vertexTrees = (r.vacTrees i M).vertexTrees) {x : ℕ} (hx : x ≠ r.graph.vacPhi i) :
    r'.wbTreeAt x = r.wbTreeAt x := by
  obtain ⟨P, Q, o, T, h₀, h₁, hP, hQ, -⟩ := vac_trees_split C M
  unfold Record.wbTreeAt
  rw [hv, h₁, h₀, wbTreeAt_split hP hQ _ _ hx]

end Shapes

end SymPlGH.Paper.Section14Record
