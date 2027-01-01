module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsJuxt

/-!
# The unshaded bigon on records: the closing of the far side of `P` against its near side (Theorem 14.10)

The content of a face closed at a letter against the string of a crossing (`Record.mgClose`, proof of Lemma 14.23,
`Boxes`, closing): for the inverse passage the dual of the node of the crossing is written first. The new content has
a sound form with the same wires and a generated map; its value is the old content closed (`NVal.closeOut`); the
earlier nodes keep their values; at most one program node and two expression nodes are written.

* `Record.mgClose_spec`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The form of the closed content. -/
def mgCForm (r : Record) (fm : BVForm) : BVForm := ⟨r.exprs.length + 1, fm.right, fm.left, r.exprs.length⟩

/-- **The content of the face `fi` closed at the letter `pos` against the string of the crossing of the node `p`**
(`Record.mgClose`), when it reads `Y₁ X X^∨ Y₂` with `|Y₁| = pos` and `X` the string of the crossing: the record changes
in the program (at most one node), the expressions (two nodes), the content of the face and the form of the old content;
the new content has the sound form `mgCForm`, found for it, with the wires of the old form and the target of its map;
its value is the old content closed; the earlier nodes keep their values. -/
theorem Record.mgClose_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen) {r : Record} {fi : ℕ} {fm : BVForm}
    (hr : FaceRot K Kt letters bank r fi fm) (hnd : (r.forms.map BVForm.node).Nodup)
    (hne : ∀ p < r.program.length, r.program.word p ≠ []) {p : ℕ} (hp : p < r.program.length) (inv : Bool)
    {Y₁ Y₂ : Word} (hv : (nodeValue K r fm.node).tgt =
      Y₁ ++ ((crossWord r.program p inv ++ WordNode.dualWord (crossWord r.program p inv)) ++ Y₂)) :
    ∃ more : WordProgram, ∃ es : List ENode,
      r.mgClose fi Y₁.length p inv = { r with
        program := r.program ++ more
        exprs := r.exprs ++ es
        faces := r.faces.modify fi (fun f => (f.1, f.2.1, r.exprs.length + 1))
        forms := r.forms.map (fun h => if h.node = fm.node then mgCForm r fm else h) } ∧
      FaceRot K Kt letters bank (r.mgClose fi Y₁.length p inv) fi (mgCForm r fm) ∧
      nodeValue K (r.mgClose fi Y₁.length p inv) (r.exprs.length + 1) =
        NVal.closeOut K.A.dim Y₁.length (crossWord r.program p inv).length (nodeValue K r fm.node) ∧
      (∀ i < r.exprs.length, nodeValue K (r.mgClose fi Y₁.length p inv) i = nodeValue K r i) ∧
      more.length ≤ 1 ∧ es.length = 2 ∧
      (∀ q < (r.program ++ more).length, (r.program ++ more).word q ≠ []) ∧
      (Gen (nodeValue K r fm.map) → Gen (nodeValue K (r.mgClose fi Y₁.length p inv) r.exprs.length)) ∧
      (∀ e ∈ es, e.NodesBelow (r.program ++ more).length) := by
  set more : WordProgram := if inv then [.dual p] else [] with hmore
  set p₀ := if inv then r.program.length else p with hp₀
  set r₀ : Record := { r with program := r.program ++ more } with hr₀
  have hr₀' : (if inv then { r with program := r.program ++ [.dual p] } else r) = r₀ := by
    cases inv <;> simp [hr₀, hmore]
  have hext : r.Extends r₀ := ⟨⟨more, rfl⟩, ⟨[], by simp [hr₀]⟩⟩
  have keep₀ : ∀ i < r.exprs.length, nodeValue K r₀ i = nodeValue K r i := fun i hi =>
    nodeValue_extend hK hext hr.backward hr.below i hi
  have hp₀l : p₀ < (r.program ++ more).length := by
    cases inv <;> simp [hp₀, hmore] <;> omega
  have hw₀ : r₀.program.word p₀ = crossWord r.program p inv := by
    cases inv
    · show (r.program ++ []).word p = _; simp [crossWord]
    · show (r.program ++ [WordNode.dual p]).word r.program.length = _
      rw [word_snoc_read]; simp [crossWord, WordNode.read]
  have hon₀ : ProgAll (MagicBlocks.OnWord letters) (r.program ++ more) := by
    cases inv
    · show ProgAll _ (r.program ++ []); rw [List.append_nil]; exact hr.on
    · exact ProgAll.snoc hr.on (onWord_dualWord (hr.on p hp))
  have hne₀ : ProgAll (fun W => W ≠ []) (r.program ++ more) := by
    cases inv
    · show ProgAll _ (r.program ++ []); rw [List.append_nil]; exact hne
    · exact ProgAll.snoc (P := fun W => W ≠ []) hne (by simpa [WordNode.read, WordNode.dualWord] using hne p hp)
  have hB₀ : Backward (r.program ++ more) := by
    cases inv
    · simpa [hmore] using hr.backward
    · intro i hi
      simp only [hmore, ite_true, List.length_append, List.length_singleton] at hi ⊢
      by_cases h₁ : i < r.program.length
      · rw [List.getElem_append_left h₁]; exact hr.backward i h₁
      · have : i = r.program.length := by omega
        subst this
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        exact hp
  have hfo₀ : r₀.formOfNode (r₀.contentOf fi) = some fm := hr.form
  have hf₀ : r₀.FormSoundAt K Kt fm := hr.sound.extend_mg hK hext hr.backward hr.below
  have hn : fm.node < r.exprs.length := hr.sound.1
  have hm : fm.map < r.exprs.length := hr.sound.2.1
  have hv₀ : (nodeValue K r₀ fm.node).tgt =
      Y₁ ++ ((r₀.program.word p₀ ++ WordNode.dualWord (r₀.program.word p₀)) ++ Y₂) := by
    rw [keep₀ _ hn, hv, hw₀]
  have hJ₀ : (nodeValue K r₀ fm.map).tgt = (nodeValue K r₀ fm.node).tgt := by
    rw [keep₀ _ hn, keep₀ _ hm, hr.mapTgt]
  have hY₀ : MagicBlocks.OnWord letters (r₀.program.word p₀) := hon₀ p₀ hp₀l
  have key := formSound_close hdim PL hf₀ p₀ hY₀ hv₀ hJ₀
  set c₁ : ENode := .close fm.map Y₁.length p₀
  set c₂ : ENode := .close fm.node Y₁.length p₀
  set r₂ := r₀.pushExprs [c₁, c₂] with hr₂
  have hr₂' : r₂ = (r₀.pushExpr c₁).pushExpr c₂ := rfl
  have hrw : r.mgClose fi Y₁.length p inv =
      (r₂.setContent fi (r.exprs.length + 1)).setForm fm.node (mgCForm r fm) := by
    unfold Record.mgClose
    simp only [hr₀']
    rw [hfo₀]
    rfl
  have hshape : r.mgClose fi Y₁.length p inv = { r with
      program := r.program ++ more
      exprs := r.exprs ++ [c₁, c₂]
      faces := r.faces.modify fi (fun f => (f.1, f.2.1, r.exprs.length + 1))
      forms := r.forms.map (fun h => if h.node = fm.node then mgCForm r fm else h) } := by
    rw [hrw, hr₂, pushExprs_eq_with]; rfl
  have hvC : ∀ i, nodeValue K (r.mgClose fi Y₁.length p inv) i = nodeValue K r₂ i := fun i => by
    rw [hrw]; rfl
  have v₁ : nodeValue K r₂ r.exprs.length =
      NVal.closeOut K.A.dim Y₁.length (crossWord r.program p inv).length (nodeValue K r fm.map) := by
    rw [hr₂', nodeValue_pushExpr_lt K _ _ (by simp [hr₀]), show r.exprs.length = r₀.exprs.length from rfl,
      nodeValue_pushExpr_last]
    show NVal.closeOut K.A.dim Y₁.length (r₀.program.word p₀).length (nodeValue K r₀ fm.map) = _
    rw [hw₀, keep₀ _ hm]
  have v₂ : nodeValue K r₂ (r.exprs.length + 1) =
      NVal.closeOut K.A.dim Y₁.length (crossWord r.program p inv).length (nodeValue K r fm.node) := by
    rw [hr₂', show r.exprs.length + 1 = (r₀.pushExpr c₁).exprs.length by simp [hr₀], nodeValue_pushExpr_last]
    show NVal.closeOut K.A.dim Y₁.length ((r₀.pushExpr c₁).program.word p₀).length (nodeValue K (r₀.pushExpr c₁) fm.node) = _
    rw [Record.pushExpr_program, hw₀, nodeValue_pushExpr_lt K r₀ c₁ (by simpa [hr₀] using hn), keep₀ _ hn]
  have keep₂ : ∀ i < r.exprs.length, nodeValue K r₂ i = nodeValue K r i := fun i hi => by
    rw [hr₂, nodeValue_pushExprs_lt K r₀ _ (by simpa [hr₀] using hi), keep₀ i hi]
  have hbelow₂ : ∀ e ∈ [c₁, c₂], e.NodesBelow (r.program ++ more).length := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact hp₀l
  refine ⟨more, [c₁, c₂], hshape, ?_, by rw [hvC, v₂], fun i hi => by rw [hvC, keep₂ i hi], by cases inv <;> simp [hmore],
    rfl, fun q hq => hne₀ q hq, fun g => ?_, hbelow₂⟩
  · refine ⟨by rw [hshape]; exact hB₀, fun e he => ?_, by rw [hshape]; exact hon₀, by rw [hshape]; simpa using hr.face,
      ?_, ?_, ?_, ?_, hr.right, hr.left, ?_⟩
    · rw [hshape] at he ⊢
      rcases List.mem_append.mp he with he | he
      · exact ENode.nodesBelow_mono (show r.program.length ≤ (r.program ++ more).length by simp) e (hr.below e he)
      · exact hbelow₂ e he
    · rw [hrw]
      have hc : (r₂.setContent fi (r.exprs.length + 1)).contentOf fi = r.exprs.length + 1 :=
        Record.contentOf_setContent _ (by rw [hr₂, pushExprs_faces]; exact hr.face) _
      show ((r₂.setContent fi (r.exprs.length + 1)).setForm fm.node (mgCForm r fm)).formOfNode
        ((r₂.setContent fi (r.exprs.length + 1)).contentOf fi) = _
      rw [hc]
      refine Record.formOfNode_setForm _ ⟨fm, by rw [Record.setContent_forms, hr₂, pushExprs_forms]; exact hr.mem, rfl⟩
        fun h hh => ?_
      rw [Record.setContent_forms, hr₂, pushExprs_forms] at hh
      have := hr.nodes h hh
      show h.node ≠ r.exprs.length + 1
      omega
    · rw [hshape]; exact List.mem_map.mpr ⟨fm, hr.mem, by simp⟩
    · intro h hh
      rw [hshape] at hh ⊢
      obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
      have := hr.nodes h' hh'
      simp only [List.length_append, List.length_cons, List.length_nil]
      split
      · show r.exprs.length + 1 < _; omega
      · omega
    · exact key.of_eq (by rw [hshape]; rfl) (by rw [hshape]; simp [Record.pushExpr, hr₀])
    · show (nodeValue K _ r.exprs.length).tgt = (nodeValue K _ (r.exprs.length + 1)).tgt
      rw [hvC, hvC, v₁, v₂]
      simp only [NVal.closeOut, hr.mapTgt]
  · rw [hvC, v₁]
    have hmv : (nodeValue K r fm.map).tgt =
        Y₁ ++ ((crossWord r.program p inv ++ WordNode.dualWord (crossWord r.program p inv)) ++ Y₂) := by
      rw [hr.mapTgt, hv]
    exact M.close (by rw [← hw₀]; exact hY₀) hmv g
