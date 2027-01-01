module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvBelow

/-!
# The unshaded bigon on records: cups and rotations replace a content with its form (proof of Lemma 14.23)

A cup placed in a content (`Record.cupFace`), a rotation across the string of a node (`Record.rotFace`) and a rotation
by the first item (`Record.rotItemFace`) are replacements of the content of the face and its form
(`Record.FaceSwap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem Record.formOfNode_mem_node {s : Record} {c : ℕ} {fm : BVForm} (h : s.formOfNode c = some fm) :
    fm ∈ s.forms ∧ fm.node = c := by
  unfold Record.formOfNode at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem cupFace_swap {s : Record} {fi : ℕ} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (P pos : ℕ) :
    s.FaceSwap (s.cupFace P fi pos) fi fm ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩
      [.placeCup P fm.map pos, .placeCup P fm.node pos] := by
  obtain ⟨hmem, hnode⟩ := Record.formOfNode_mem_node hfo
  have hrw : s.cupFace P fi pos = ((s.pushExprs [.placeCup P fm.map pos, .placeCup P fm.node pos]).setContent fi
      (s.exprs.length + 1)).setForm fm.node ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ := by
    unfold Record.cupFace; rw [hfo]
  rw [hrw]
  refine ⟨⟨[], by simp [Record.setForm, Record.setContent, Record.pushExprs_program]⟩,
    by simp [Record.setForm, Record.setContent, Record.pushExprs_exprs],
    by simp [Record.setForm, Record.setContent, Record.pushExprs_forms],
    by simp [Record.setForm, Record.setContent, Record.pushExprs_faces], hfi, hnode.symm, hmem,
    ⟨by simp, by simp [Record.setForm, Record.setContent, Record.pushExprs_exprs]⟩,
    ⟨le_refl _, by simp [Record.setForm, Record.setContent, Record.pushExprs_exprs]⟩, by simp,
    ⟨[], ?_, List.nodup_nil, by simp⟩, rfl⟩
  simp only [List.flatMap_cons, List.flatMap_nil, ENode.argRefs, ENode.refs, List.cons_append, List.nil_append,
    List.append_nil]
  exact List.Perm.swap _ _ _

theorem rotFace_swap (ops : KitFormOps K Kt letters bank Gen) {s : Record} {fi : ℕ} {fm : BVForm}
    (hfi : fi < s.faces.length) (hfo : s.formOfNode (s.contentOf fi) = some fm) (p k : ℕ) :
    s.FaceSwap (s.rotFace ops fi p k) fi fm (rotateForm ops s fm p) (rotateNodes ops s fm p k) := by
  obtain ⟨hmem, hnode⟩ := Record.formOfNode_mem_node hfo
  have hrw : s.rotFace ops fi p k = ((s.pushExprs (rotateNodes ops s fm p k)).setContent fi
      (s.exprs.length + 4)).setForm fm.node (rotateForm ops s fm p) := by
    unfold Record.rotFace; rw [hfo]
  have hlen : (rotateNodes ops s fm p k).length = 5 := rfl
  rw [hrw]
  refine ⟨⟨[], by simp [Record.setForm, Record.setContent, Record.pushExprs_program]⟩,
    by simp [Record.setForm, Record.setContent, Record.pushExprs_exprs],
    by simp [Record.setForm, Record.setContent, Record.pushExprs_forms],
    by simp [Record.setForm, Record.setContent, Record.pushExprs_faces, rotateForm], hfi, hnode.symm, hmem,
    ⟨by simp [rotateForm], by simp [Record.setForm, Record.setContent, Record.pushExprs_exprs, rotateForm, hlen]⟩,
    ⟨by simp [rotateForm], by simp [Record.setForm, Record.setContent, Record.pushExprs_exprs, rotateForm, hlen]⟩,
    by simp [rotateForm], ⟨[s.exprs.length, s.exprs.length + 1, s.exprs.length + 2], ?_, by simp,
      by simp [rotateForm]⟩, ?_⟩
  · have hR : (rotSideNode ops true (s.program.word p) p fm.right).argRefs = [] := by
      cases fm.right <;> rfl
    have hL : (rotSideNode ops false (s.program.word p) p fm.left).argRefs = [] := by
      cases fm.left <;> rfl
    simp only [rotateNodes, List.flatMap_cons, List.flatMap_nil, hR, hL, List.nil_append]
    simp only [ENode.argRefs, ENode.refs, List.cons_append, List.nil_append, List.append_nil]
    rw [List.perm_iff_count]
    intro c
    simp only [List.count_cons, List.count_nil]
    split_ifs <;> omega
  · have hR : (rotSideNode ops true (s.program.word p) p fm.right).mapRefs = [] := by
      cases fm.right <;> rfl
    have hL : (rotSideNode ops false (s.program.word p) p fm.left).mapRefs = [] := by
      cases fm.left <;> rfl
    simp only [rotateNodes, List.flatMap_cons, List.flatMap_nil, hR, hL, List.nil_append]
    simp [ENode.mapRefs]

/-- A replacement after a node appended to the program is a replacement. -/
theorem Record.FaceSwap.of_pushWord {s s' : Record} {nd : WordNode ℕ ℕ} {fi : ℕ} {fm fm' : BVForm}
    {new : List ENode} (h : (s.pushWord nd).FaceSwap s' fi fm fm' new) : s.FaceSwap s' fi fm fm' new := by
  obtain ⟨⟨more, hm⟩, he, hfo, hfa, hfi, hc, hmem, hn, hmp, hne, ha, hmr⟩ := h
  exact ⟨⟨nd :: more, by rw [hm]; simp⟩, he, hfo, hfa, hfi, hc, hmem, hn, hmp, hne, ha, hmr⟩

/-- A node that is no fixed tensor or map of the kit. -/
def ENode.NotFixed : ENode → Prop
  | .fixed _ _ _ => False
  | .fixedMap _ _ _ => False
  | _ => True

theorem rotSideNode_facts (ops : KitFormOps K Kt letters bank Gen) (s : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) :
    (rotSideNode ops s Q p o).refs = [] ∧ (rotSideNode ops s Q p o).NotFixed := by
  cases o <;> exact ⟨rfl, trivial⟩

theorem rotItemFace_swap (ops : KitFormOps K Kt letters bank Gen) {s : Record} {fi : ℕ} {fm : BVForm}
    (hfi : fi < s.faces.length) (hfo : s.formOfNode (s.contentOf fi) = some fm) (it : Item) :
    ∃ (eR eL : ENode) (k c : ℕ), s.FaceSwap (s.rotItemFace ops fi it) fi fm
      (rotItemForm ops s.exprs.length fm (it.word s.program))
      [eR, eL, .rotMap s.exprs.length (s.exprs.length + 1) fm.map k, .scalar c (s.exprs.length + 2),
        .rotate fm.node k] ∧ eR.refs = [] ∧ eL.refs = [] ∧ eR.NotFixed ∧ eL.NotFixed := by
  rcases it with ⟨p, bb⟩ | a
  · cases bb with
    | true =>
      obtain ⟨r₁, f₁⟩ := rotSideNode_facts ops true (s.program.word p) p fm.right
      obtain ⟨r₂, f₂⟩ := rotSideNode_facts ops false (s.program.word p) p fm.left
      refine ⟨_, _, (s.program.word p).length, ops.rotConst fm.right fm.left (s.program.word p), ?_, r₁, r₂, f₁, f₂⟩
      have h := rotFace_swap ops hfi hfo p (s.program.word p).length
      have e : rotateForm ops s fm p = rotItemForm ops s.exprs.length fm ((Item.node p true).word s.program) := by
        simp only [rotateForm, rotItemForm, Item.word, dualWord_dualWord]
      rw [e] at h
      exact h
    | false =>
      obtain ⟨r₁, f₁⟩ := rotSideNode_facts ops true ((s.program ++ [WordNode.dual p]).word s.program.length)
        s.program.length fm.right
      obtain ⟨r₂, f₂⟩ := rotSideNode_facts ops false ((s.program ++ [WordNode.dual p]).word s.program.length)
        s.program.length fm.left
      refine ⟨_, _, (s.program.word p).length,
        ops.rotConst fm.right fm.left ((s.program ++ [WordNode.dual p]).word s.program.length), ?_, r₁, r₂, f₁, f₂⟩
      have h := (rotFace_swap ops (s := s.pushWord (WordNode.dual p)) hfi hfo s.program.length
        (s.program.word p).length).of_pushWord
      have e : rotateForm ops (s.pushWord (WordNode.dual p)) fm s.program.length =
          rotItemForm ops s.exprs.length fm ((Item.node p false).word s.program) := by
        simp only [rotateForm, rotItemForm, Item.word, Record.pushWord_program, word_snoc]; rfl
      rw [e] at h
      exact h
  · obtain ⟨r₁, f₁⟩ := rotSideNode_facts ops true ((s.program ++ [WordNode.letter a.1 (!a.2)]).word s.program.length)
      s.program.length fm.right
    obtain ⟨r₂, f₂⟩ := rotSideNode_facts ops false ((s.program ++ [WordNode.letter a.1 (!a.2)]).word s.program.length)
      s.program.length fm.left
    refine ⟨_, _, 1,
      ops.rotConst fm.right fm.left ((s.program ++ [WordNode.letter a.1 (!a.2)]).word s.program.length), ?_, r₁, r₂, f₁,
      f₂⟩
    have h := (rotFace_swap ops (s := s.pushWord (WordNode.letter a.1 (!a.2))) hfi hfo s.program.length 1).of_pushWord
    have e : rotateForm ops (s.pushWord (WordNode.letter a.1 (!a.2))) fm s.program.length =
        rotItemForm ops s.exprs.length fm ((Item.wire a).word s.program) := by
      simp only [rotateForm, rotItemForm, Item.word, Record.pushWord_program, word_snoc]; rfl
    rw [e] at h
    exact h

end SymPlGH.Paper.Section14Record
