module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccDefs

/-!
# The nodes that the clearing writes (Theorem 14.10, Lemma 14.23)

The clearing writes only concatenations and duals after the program (`RTree.bare_cdExt`): a crossing joins the stack
by a concatenation (and the dual of its string when it passes the other way), a readout leaf absorbs a stack by a
dual and two concatenations. So every letter leaf of the cleared program is an old node (`clearVertex_oldLeaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The program `ws'` is `ws` with concatenations and duals written after it.** -/
def CDExt (ws ws' : WordProgram) : Prop :=
  ∃ more, ws' = ws ++ more ∧ ∀ n ∈ more, (∃ a, n = .dual a) ∨ ∃ a b, n = .cat a b

theorem CDExt.refl (ws : WordProgram) : CDExt ws ws := ⟨[], by simp, by simp⟩

theorem CDExt.trans {ws ws' ws'' : WordProgram} (h₁ : CDExt ws ws') (h₂ : CDExt ws' ws'') : CDExt ws ws'' := by
  obtain ⟨m₁, rfl, h₁⟩ := h₁
  obtain ⟨m₂, rfl, h₂⟩ := h₂
  refine ⟨m₁ ++ m₂, by simp, ?_⟩
  intro n hn
  rcases List.mem_append.mp hn with hn | hn
  · exact h₁ n hn
  · exact h₂ n hn

theorem pushNode_cdExt (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    CDExt ws (pushNode ws acc p inv).2 := by
  rcases acc with _ | P <;> cases inv
  · exact CDExt.refl ws
  · exact ⟨[.dual p], rfl, by simp⟩
  · exact ⟨[.cat p P], rfl, by simp⟩
  · exact ⟨[.dual p, .cat ws.length P], rfl, by simp⟩

theorem absorbNodes_cdExt (ws : WordProgram) (p z : ℕ) (inv : Bool) : CDExt ws (ws ++ absorbNodes ws p z inv) := by
  refine ⟨_, rfl, ?_⟩
  unfold absorbNodes
  split <;> simp

mutual
/-- **The clearing of a tree writes only concatenations and duals.** -/
theorem RTree.bare_cdExt : ∀ (t : RTree) (acc : Option ℕ) (s : BState), CDExt s.1 (t.bare acc s).2.1
  | .equality .nil, none, s => CDExt.refl s.1
  | .equality .nil, some _, s => CDExt.refl s.1
  | .equality (.cons t rest), acc, s => by
    rw [RTree.bare_equality_cons]; exact RForest.bare_cdExt (.cons t rest) acc s
  | .crossing _ p inv c, acc, s => by
    rw [RTree.bare_crossing]
    exact (pushNode_cdExt s.1 acc p inv).trans (RTree.bare_cdExt c _ _)
  | .readout _ _ _ _, none, s => CDExt.refl s.1
  | .readout _ _ z _, some P, s => absorbNodes_cdExt s.1 P z false
  | .corner _, none, s => CDExt.refl s.1
  | .corner _, some _, s => CDExt.refl s.1

theorem RForest.bare_cdExt : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), CDExt s.1 (cs.bare acc s).2.1
  | .nil, _, s => CDExt.refl s.1
  | .cons t rest, acc, s => by
    rw [RForest.bare_cons]
    exact (RTree.bare_cdExt t acc s).trans (RForest.bare_cdExt rest acc _)
end

theorem CDExt.letter {ws ws' : WordProgram} (h : CDExt ws ws') {q c : ℕ} {o : Bool}
    (hq : ws'.getD q .empty = .letter c o) : q < ws.length ∧ ws.getD q .empty = .letter c o := by
  obtain ⟨more, rfl, hm⟩ := h
  by_cases hql : q < ws.length
  · refine ⟨hql, ?_⟩
    rw [List.getD_append _ _ _ _ hql] at hq
    exact hq
  · exfalso
    rw [List.getD_append_right _ _ _ _ (by omega)] at hq
    by_cases hq' : q - ws.length < more.length
    · rw [List.getD_eq_getElem _ _ hq'] at hq
      rcases hm _ (List.getElem_mem hq') with ⟨a, ha⟩ | ⟨a, b, ha⟩ <;> rw [ha] at hq <;> cases hq
    · rw [List.getD_eq_default _ _ (by omega)] at hq
      cases hq

theorem clearData_cdExt {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
    (hi : r.hubIndex x < r.vertexTrees.length) (hd : r.clearData x = some (ρ, ch, gp, ws)) : CDExt r.program ws := by
  obtain ⟨-, -, -, rfl⟩ := Record.clearData_parts hi hd
  exact RTree.bare_cdExt (r.cvTree x) none r.cvState

/-- **Every letter leaf of the cleared program is an old node.** -/
theorem clearVertex_oldLeaf {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
    (hi : r.hubIndex x < r.vertexTrees.length) (hd : r.clearData x = some (ρ, ch, gp, ws)) (q : ℕ)
    (hq : ∃ c o, (r.clearVertex x).program.getD q .empty = .letter c o) : q < r.program.length := by
  obtain ⟨c, o, hq⟩ := hq
  rw [Record.clearVertex_program hd] at hq
  exact ((clearData_cdExt hi hd).letter hq).1

end SymPlGH.Paper.Section14Record
