module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentDisk

/-!
# The unshaded bigon on records: the content of the face beyond the stem (Theorem 14.10, `The content`)

The content `C` of the face beyond the stem of the deleted `Q`, rotated by its first `n₁` letters, juxtaposed with
a vector `β` on one letter and rotated back by its first `n₂` letters, reads at `L₁ x L₂` the content at `L₁ L₂`
times `β` at `x` (`beyond_f`). The string of the node written by `dualChain` is the dual of the strings of the items
(`word_dualChain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- A rotation of a vector by its first `n` letters, read at a split index list. -/
theorem rotateOut_f_split (C : NVal) (n : ℕ) (A B : List ℕ) (hA : A.length = n) (hl : C.tgt.length = A.length + B.length)
    (i : List ℕ) : (NVal.rotateOut n C).f (B ++ A) i = C.f (A ++ B) i := by
  simp only [NVal.rotateOut]
  have e : C.tgt.length - n = B.length := by omega
  rw [e, List.drop_left, List.take_left]

/-- **The content beyond the stem after the vacuum step** at an index list `L₁ x L₂`. -/
theorem beyond_f (C β : NVal) (L₁ L₂ : List ℕ) (x : ℕ) (hl : C.tgt.length = L₁.length + L₂.length)
    (hβ : β.tgt.length = 1) :
    (NVal.rotateOut L₂.length ((NVal.rotateOut L₁.length C).tensor β)).f (L₁ ++ x :: L₂) [] =
      C.f (L₁ ++ L₂) [] * β.f [x] [] := by
  have h₁ : (NVal.rotateOut L₁.length C).tgt.length = L₂.length + L₁.length := by
    simp only [NVal.rotateOut, List.length_append, List.length_drop, List.length_take]
    omega
  have e : L₁ ++ x :: L₂ = (L₁ ++ [x]) ++ L₂ := by simp
  rw [e, rotateOut_f_split _ _ L₂ (L₁ ++ [x]) rfl (by simp [NVal.tensor, h₁, hβ]; omega)]
  simp only [NVal.tensor, h₁, List.take_nil, List.drop_nil]
  rw [show L₂ ++ (L₁ ++ [x]) = (L₂ ++ L₁) ++ [x] by simp, List.take_left' (by simp),
    List.drop_left' (by simp), rotateOut_f_split _ _ L₁ L₂ rfl hl]

theorem vac_dualWord_dualWord (W : Word) : WordNode.dualWord (WordNode.dualWord W) = W := by
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

theorem vac_dualWord_append (U V : Word) :
    WordNode.dualWord (U ++ V) = WordNode.dualWord V ++ WordNode.dualWord U := by
  simp [WordNode.dualWord]

/-- **The string an item reads**, as its node's string or the dual of it (`Record.itemDualFlag`). -/
theorem itemWord_flag (r : Record) (it : RItem) :
    r.itemWord it = if r.itemDualFlag it then WordNode.dualWord (r.program.word it.node)
      else r.program.word it.node := by
  unfold Record.itemWord Record.itemDualFlag
  rcases it with ⟨key, side, node⟩
  rcases side with _ | _ | _ <;>
    cases (r.rtrees.map (RTree.invOf key)).reduceOption.headD false <;>
    simp [crossWord, vac_dualWord_dualWord]

theorem word_dualItemNode (r : Record) (ws : WordProgram) (it : RItem) (_hn : it.node < ws.length)
    (hw : ws.word it.node = r.program.word it.node) :
    (ws ++ (dualItemNode r ws.length it).1).word (dualItemNode r ws.length it).2 =
      WordNode.dualWord (r.itemWord it) := by
  rw [itemWord_flag]
  unfold dualItemNode
  by_cases h : r.itemDualFlag it
  · simp only [h, ↓reduceIte, List.append_nil, vac_dualWord_dualWord, hw]
  · simp only [h, ↓reduceIte, Bool.false_eq_true]
    rw [word_snoc]
    simp [WordNode.read, hw]

/-- **The node of the dual chain** lies on the program with the chain written, and reads the dual of the strings of
the items. -/
theorem word_dualChain (r : Record) :
    ∀ (Y : List RItem) (ws : WordProgram), Y ≠ [] →
      (∀ it ∈ Y, it.node < ws.length ∧ ws.word it.node = r.program.word it.node) →
      (dualChain r ws.length Y).2 < ws.length + (dualChain r ws.length Y).1.length ∧
      (ws ++ (dualChain r ws.length Y).1).word (dualChain r ws.length Y).2 =
        WordNode.dualWord (Y.flatMap r.itemWord)
  | [], _, h, _ => absurd rfl h
  | [it], ws, _, hY => by
    obtain ⟨hn, hw⟩ := hY it List.mem_cons_self
    refine ⟨?_, by simpa [dualChain] using word_dualItemNode r ws it hn hw⟩
    simp only [dualChain, dualItemNode]
    split <;> simp; omega
  | it :: it' :: rest, ws, _, hY => by
    obtain ⟨ha, hwa⟩ := word_dualChain r (it' :: rest) ws (List.cons_ne_nil _ _)
      fun x hx => hY x (List.mem_cons_of_mem _ hx)
    obtain ⟨hn, hw⟩ := hY it List.mem_cons_self
    set a := dualChain r ws.length (it' :: rest) with hadef
    have hlen : (ws ++ a.1).length = ws.length + a.1.length := by simp
    have hn' : it.node < (ws ++ a.1).length := by rw [hlen]; omega
    have hw' : (ws ++ a.1).word it.node = r.program.word it.node := by
      rw [WordProgram.word_append _ _ hn, hw]
    have hb := word_dualItemNode r (ws ++ a.1) it hn' hw'
    rw [hlen] at hb
    set b := dualItemNode r (ws.length + a.1.length) it with hbdef
    have hblt : b.2 < ws.length + a.1.length + b.1.length := by
      simp only [hbdef, dualItemNode]
      split <;> simp; omega
    have hd : dualChain r ws.length (it :: it' :: rest) =
        (a.1 ++ b.1 ++ [.cat a.2 b.2], ws.length + a.1.length + b.1.length) := rfl
    rw [hd]
    refine ⟨by simp; omega, ?_⟩
    have e : ws ++ (a.1 ++ b.1 ++ [WordNode.cat a.2 b.2]) = (ws ++ a.1 ++ b.1) ++ [WordNode.cat a.2 b.2] := by simp
    have l₂ : (ws ++ a.1 ++ b.1).length = ws.length + a.1.length + b.1.length := by simp; omega
    rw [e, ← l₂, word_snoc]
    simp only [WordNode.read]
    rw [show ws ++ a.1 ++ b.1 = ws ++ a.1 ++ b.1 from rfl, WordProgram.word_append _ _ (by simp; omega), hwa]
    rw [show ws ++ a.1 ++ b.1 = (ws ++ a.1) ++ b.1 from rfl] at *
    rw [hb]
    simp only [List.flatMap_cons, vac_dualWord_append, List.append_assoc]

end SymPlGH.Paper.Section14Record
