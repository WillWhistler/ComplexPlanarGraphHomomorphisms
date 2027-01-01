module

public import SymPlGH.Paper.Section14RecordPlusEval

/-!
# The words of the island cores in the evaluation program (Section 14.10)

The evaluation program of a record is the program of `D⁺` followed by the words of the island cores of its detached
nodes, node by node (`evalWords_append`, `evalWords_prefix`). At a detached node `i` the words of its island core are
written right after those of the earlier nodes (`evalProgram_at_detached`), so every word of its island core is the
concatenated word of its port list (`word_evalProgram_island`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (ws : WordProgram)

theorem evalWords_append : ∀ (acc : WordProgram) (l₁ l₂ : List ENode),
    evalWords Cat Ev K ws acc (l₁ ++ l₂) = evalWords Cat Ev K ws (evalWords Cat Ev K ws acc l₁) l₂
  | _, [], _ => rfl
  | acc, e :: l₁, l₂ => by
      cases e with
      | detached t w =>
          simp only [List.cons_append, evalWords]
          cases evalDetached Cat Ev K ws t w with
          | none => exact evalWords_append acc l₁ l₂
          | some sg => exact evalWords_append _ l₁ l₂
      | _ => exact evalWords_append acc l₁ l₂

theorem evalWords_prefix : ∀ (acc : WordProgram) (es : List ENode), ∃ m, evalWords Cat Ev K ws acc es = acc ++ m
  | acc, [] => ⟨[], by simp [evalWords]⟩
  | acc, e :: rest => by
      cases e with
      | detached t w =>
          simp only [evalWords]
          cases evalDetached Cat Ev K ws t w with
          | none => exact evalWords_prefix acc rest
          | some sg =>
              obtain ⟨m, hm⟩ := evalWords_prefix (acc ++ crossNodesSeq id acc.length
                (islandPortLists (Ev.leafP ws) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2)) rest
              exact ⟨_, hm.trans (List.append_assoc _ _ _)⟩
      | _ => exact evalWords_prefix acc rest

variable (r : Record)

/-- **The words of the island core of a detached node** are written right after those of the earlier nodes. -/
theorem evalProgram_at_detached {i : ℕ} {t : RTree} {w : ℕ} (hlt : i < r.exprs.length)
    (hi : r.exprs.getD i (.cup 0) = .detached t w) {sg : Bool × ℕ × GPTree}
    (hd : evalDetached Cat Ev K r.program t w = some sg) :
    ∃ m, Record.evalProgram Cat Ev K r =
      evalWords Cat Ev K r.program (Cat.plusProgram r.program) (r.exprs.take i) ++
        crossNodesSeq id (evalBase Cat Ev K r i)
          (islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2) ++ m := by
  have hdrop : r.exprs.drop i = .detached t w :: r.exprs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hi
    exact hi
  obtain ⟨m, hm⟩ := evalWords_prefix Cat Ev K r.program
    (evalWords Cat Ev K r.program (Cat.plusProgram r.program) (r.exprs.take i) ++ crossNodesSeq id
      (evalBase Cat Ev K r i) (islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2))
    (r.exprs.drop (i + 1))
  refine ⟨m, ?_⟩
  unfold Record.evalProgram
  conv_lhs => rw [← List.take_append_drop i r.exprs, evalWords_append, hdrop]
  simp only [evalWords, hd]
  exact hm

/-- **Every word of the island core of a detached node is the concatenated word of its port list**, when the ports
are nodes of the earlier program. -/
theorem word_evalProgram_island {i : ℕ} {t : RTree} {w : ℕ} (hlt : i < r.exprs.length)
    (hi : r.exprs.getD i (.cup 0) = .detached t w) {sg : Bool × ℕ × GPTree}
    (hd : evalDetached Cat Ev K r.program t w = some sg)
    (good : ∀ ξ ∈ islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2,
      ∀ e ∈ ξ.map Prod.fst, e < evalBase Cat Ev K r i)
    (k : ℕ) (ξ : List (ℕ × Bool))
    (hk : (islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2)[k]? = some ξ) :
    (Record.evalProgram Cat Ev K r).word
        (islandAddr (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) (evalBase Cat Ev K r i) sg.2.2 k) =
      crossWord (evalWords Cat Ev K r.program (Cat.plusProgram r.program) (r.exprs.take i)).word ξ := by
  obtain ⟨m, hm⟩ := evalProgram_at_detached Cat Ev K r hlt hi hd
  rw [hm]
  have hlen : (islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2).length > k := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hk
    cases hk
  have hlt' := (crossSeqAddress_lt id (evalBase Cat Ev K r i)
    (islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2) k hlen).2
  rw [WordProgram.word_append _ _ (by simp only [List.length_append]; unfold evalBase at hlt' ⊢; exact hlt')]
  exact word_islandAddr (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) _ sg.2.2 good k ξ hk

end SymPlGH.Paper.Section14Record
