module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNewNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxedFacts

/-!
# No occurrence of a new node in a record with a tree put into a box (Lemma 14.40, (R3); Lemma 14.22)

An expression whose every occurrence of `Q` is chained to one at its target carries no occurrence of `Q` when no port
of its target has one (`noBlocks_of_freshRepX`). A node `q` has no occurrence in a record with a tree put into a box
(`Record.treeBoxed_noWOcc`) when it has none in the contents of the faces of the record, none in the box, and none in
the nodes of the crossings and readout leaves of the record and of the items of the tree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem noBlocks_of_freshRepX {ws : WordProgram} {e : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ}
    (hF : FreshRepX Cat ws e W Q) (hW : ∀ w ∈ W, portOccs (Cat.plusProgram ws) Q w = []) :
    ∀ B, ¬ OccAtO Cat ws e 0 Q B := fun B hB => by
  obtain ⟨L, w, R, kd, TB, ht, -⟩ := hF B hB
  have hk := ht.2.1
  rw [hW w (by rw [ht.1]; simp)] at hk
  simp at hk

/-- **No occurrence of a node in a record with a tree put into a box** (see the head of the file). -/
theorem Record.treeBoxed_noWOcc {r : Record} {i root : ℕ} {t : RTree} {kf : ℕ → ℕ} {c : ℕ}
    (hi : r.vertexTrees[i]? = some (root, t)) {q : ℕ}
    (hold : ∀ f, f < r.faces.length → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f))
        (Cat.flatAddr r.program q) p x)
    (hbox : ∀ B, ¬ OccAtO Cat r.program (Record.nodeTagged Cat K r c) 0 (Cat.flatAddr r.program q) B)
    (hitems : ∀ p', ((∃ κ, (κ, p') ∈ Record.crossingItems r) ∨ (∃ κ d, (κ, p', d) ∈ Record.readoutItems r) ∨
        ∃ j, j < t.ritems.length ∧ p' = (tItem t j).node) →
      ∀ b, portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program p', b) = []) :
    ∀ p x, ¬ Record.WOcc Cat K (r.treeBoxed i t kf c) q p x := by
  have hfc : ∀ f, f < r.faces.length →
      Record.faceContent (r.treeBoxed i t kf c) f = Record.faceContent r f := fun f hf => by
    unfold Record.faceContent; rw [Record.treeBoxed_getD_old hf]
  have hbc : Record.faceContent (r.treeBoxed i t kf c) r.faces.length = c := by
    unfold Record.faceContent; rw [Record.treeBoxed_getD_box]
  intro p x hw
  cases x with
  | content f y =>
    obtain ⟨hf, hocc⟩ := hw
    rw [Record.treeBoxed_faces_length] at hf
    have hn : Record.nodeTagged Cat K (r.treeBoxed i t kf c) = Record.nodeTagged Cat K r := rfl
    rw [hn] at hocc
    rcases Nat.lt_or_ge f r.faces.length with h1 | h1
    · rw [hfc f h1] at hocc
      exact hold f h1 p y hocc
    · have : f = r.faces.length := by omega
      subst this
      rw [hbc] at hocc
      obtain ⟨-, B, hB, -⟩ := (occLetter_iff _ _ _ _ _).mp hocc
      exact hbox B hB
  | side κ cc k =>
    obtain ⟨-, -, p', hp', kd, hkd, -⟩ := hw
    have hz : portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program p', Record.sideDual (r.treeBoxed i t kf c) κ cc) = [] := by
      apply hitems p'
      rcases hp' with hp' | ⟨d, hp'⟩
      · rcases Record.treeBoxed_cross hi hp' with h | h
        · exact .inl ⟨κ, h⟩
        · exact .inr (.inr h)
      · exact .inr (.inl ⟨κ, d, Record.treeBoxed_read_items hi hp'⟩)
    have : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program p', Record.sideDual (r.treeBoxed i t kf c) κ cc) := hkd
    rw [hz] at this
    simp at this

end SymPlGH.Paper.Section14Record
