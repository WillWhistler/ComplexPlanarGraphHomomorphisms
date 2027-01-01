module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain
public import SymPlGH.Paper.Section14RecordPlusEval

/-!
# The evaluation expression of a record by templates (Section 14.10)

The template of a node of the evaluation expression (`evalTemplate`) is the tokens of the island core at a detached
tree, the tokens of the fixed tensor read at its outputs at a fixed tensor, and the template of `D⁺`
(`PlusCatalogue.nodeTemplate`) at every other node. Over the tokens of the earlier nodes it gives the tokens of the
evaluation of every node (`tokens_evalNode`), so the templates of all nodes give the tokens of the evaluations of all
nodes (`tokens_evalFrom`) and of the evaluation expression (`tokens_evalWithG`). A template reads the earlier nodes
only at the nodes the node refers to (`segRefs_evalTemplate`), and the items only there (`evalTemplate_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (r : Record)

/-- **The template of a node of the evaluation expression**: the tokens of the island core of a detached tree, the
tokens of a fixed tensor read at its outputs, and the template of `D⁺` at every other node. -/
def evalTemplate (legs : ℕ → Option (List Item × List Item)) (i : ℕ) (e : ENode) : Option (List Seg) :=
  match e with
  | .detached t w => (evalIsland Cat Ev K leg r i t w).map fun x => [.inl x.tokens]
  | .fixed t s g => (evalFixed Cat leg r.program i t s g).map fun x => [.inl x.tokens]
  | .fixedMap t s g => (evalFixed Cat leg r.program i t s g).map fun x => [.inl x.tokens]
  | e => Cat.nodeTemplate r.program leg K legs i e

theorem assemble_someLit (x : List CToken) (envT : ℕ → Option (List CToken)) :
    assemble (some [.inl x]) envT = some x := by
  simp [assemble]

/-- **The tokens of the evaluation of a node are its template over the tokens of the earlier nodes**, where the node
has an evaluation. -/
theorem tokens_evalNode (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (envT : ℕ → Option (List CToken)) (henv : ∀ j y, env j = some y → envT j = some y.tokens)
    (i : ℕ) (e : ENode) (x : CExpr P.R.signature) (h : evalNode Cat Ev K leg r legs env i e = some x) :
    assemble (evalTemplate Cat Ev K leg r legs i e) envT = some x.tokens := by
  cases e
  case detached t w =>
    simp only [evalNode] at h
    simp only [evalTemplate, h, Option.map_some, assemble_someLit]
  case fixed t s g =>
    simp only [evalNode] at h
    simp only [evalTemplate, h, Option.map_some, assemble_someLit]
  case fixedMap t s g =>
    simp only [evalNode] at h
    simp only [evalTemplate, h, Option.map_some, assemble_someLit]
  all_goals (simp only [evalNode] at h; simp only [evalTemplate]; exact tokens_nodePlus Cat r.program leg K legs env envT henv i _ x h)

/-- **The tokens of the evaluations of all nodes are those of their templates**, at every node that has an
evaluation. -/
theorem tokens_evalFrom (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (accT : List (Option (List CToken))) (es : List ENode),
    accT.length = acc.length → (∀ j y, acc.getD j none = some y → accT.getD j none = some y.tokens) →
    ∀ j y, (evalFrom Cat Ev K leg r legs i acc es).getD j none = some y →
      (plusFromT (evalTemplate Cat Ev K leg r legs) i accT es).getD j none = some y.tokens
  | _, _, _, [], _, hacc => hacc
  | i, acc, accT, e :: rest, hlen, hacc => by
      rw [evalFrom, plusFromT]
      refine tokens_evalFrom legs (i + 1) _ _ rest (by simp [hlen]) ?_
      intro j y hj
      by_cases hjl : j < acc.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl, ← List.getD_eq_getElem?_getD] at hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        exact hacc j y hj
      · by_cases hje : j = acc.length
        · subst hje
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)] at hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
          simp only [Nat.sub_self, List.getElem?_singleton] at hj ⊢
          exact tokens_evalNode Cat Ev K leg r legs _ _ (fun j' y' h' => hacc j' y' h') i e y hj
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at hj
          simp at hj

/-- **The tokens of the evaluation expression of a record**, where the content of its plane has an evaluation. -/
theorem tokens_evalWithG
    (hs : ((evalFrom Cat Ev K leg r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome) :
    (Record.evalWithG Cat Ev K leg r).2.tokens =
      ((plusFromT (evalTemplate Cat Ev K leg r (r.exprLegs K)) 0 [] r.exprs).getD r.rootNode none).getD
        [idTok (Cat.emptyAddr r.program, false)] := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  rw [tokens_evalFrom Cat Ev K leg r (r.exprLegs K) 0 [] [] r.exprs rfl (by simp) r.rootNode y hy]
  unfold Record.evalWithG
  rw [hy]; rfl

/-- **A template of the evaluation reads the earlier nodes only at the nodes its node refers to.** -/
theorem segRefs_evalTemplate (legs : ℕ → Option (List Item × List Item)) (i : ℕ) (e : ENode) :
    (segRefs (evalTemplate Cat Ev K leg r legs i e)).Subperm e.refs := by
  cases e
  case detached t w => simp only [evalTemplate]; rw [segRefs_map_lit]; exact List.nil_subperm
  case fixed t s g => simp only [evalTemplate]; rw [segRefs_map_lit]; exact List.nil_subperm
  case fixedMap t s g => simp only [evalTemplate]; rw [segRefs_map_lit]; exact List.nil_subperm
  all_goals (simp only [evalTemplate]; exact segRefs_nodeTemplate Cat r.program leg K legs i _)

/-- **A template of the evaluation reads the items only at the nodes its node refers to.** -/
theorem evalTemplate_congr {legs legs' : ℕ → Option (List Item × List Item)} (i : ℕ) (e : ENode)
    (h : ∀ j ∈ e.refs, legs j = legs' j) :
    evalTemplate Cat Ev K leg r legs i e = evalTemplate Cat Ev K leg r legs' i e := by
  cases e
  case detached t w => rfl
  case fixed t s g => rfl
  case fixedMap t s g => rfl
  all_goals (simp only [evalTemplate]; exact nodeTemplate_congr Cat r.program leg K i _ h)

end SymPlGH.Paper.Section14Record
