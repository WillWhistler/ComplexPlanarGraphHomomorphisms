module

public import SymPlGH.Paper.Section14RecordPlusEval
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkCores

/-!
# The shape of the evaluation expression of `D⁺` (Section 14.10)

The evaluation expression of a record (`Record.evalWithG`) is the evaluation of its root node, written after those of
the earlier nodes. A property of expressions holds at it when it holds at the identity of the empty string and at the
evaluation of every node whose earlier evaluations have it (`evalWithG_all`). For the leaves outside the island cores
(`LeavesOut`) the evaluation of a node splits into the island core of a detached tree (`evalIsland`), a fixed tensor
read at its outputs (`evalFixed`) and the expansion of `D⁺` at the other nodes (`leavesOut_evalNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A property holds at the evaluations of a list of nodes** written after a prefix whose evaluations have it, when
it holds at the evaluation of every node whose earlier evaluations have it. -/
theorem evalFrom_all (Q : CExpr P.R.signature → Prop) (r : Record) (legs : ℕ → Option (List Item × List Item))
    (Es : List ENode)
    (hnode : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode) (c : CExpr P.R.signature), e ∈ Es →
      (∀ j c', env j = some c' → Q c') → evalNode Cat Ev K leg r legs env i e = some c → Q c) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode), (∀ e ∈ es, e ∈ Es) →
      (∀ c ∈ acc, ∀ x, c = some x → Q x) → ∀ c ∈ evalFrom Cat Ev K leg r legs i acc es, ∀ x, c = some x → Q x
  | _, acc, [], _, hacc => hacc
  | i, acc, e :: rest, hes, hacc => by
      simp only [evalFrom]
      refine evalFrom_all Q r legs Es hnode (i + 1) _ rest (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine hnode _ i e x (hes e List.mem_cons_self) ?_ hx
        intro j c' hc'
        have hmem : acc.getD j none ∈ acc ∨ acc.getD j none = none := by
          rcases Nat.lt_or_ge j acc.length with hj | hj
          · left; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          · right; exact List.getD_eq_default _ _ hj
        rcases hmem with hm | hm
        · exact hacc _ hm c' hc'
        · rw [hm] at hc'; cases hc'

/-- **A property holds at the evaluation expression of a record** when it holds at the identity of the empty string
and at the evaluation of every node whose earlier evaluations have it. -/
theorem evalWithG_all (Q : CExpr P.R.signature → Prop) (r : Record)
    (hid : Q (.identity (Cat.emptyAddr r.program, false)))
    (hnode : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode) (c : CExpr P.R.signature), e ∈ r.exprs →
      (∀ j c', env j = some c' → Q c') → evalNode Cat Ev K leg r (r.exprLegs K) env i e = some c → Q c) :
    Q (Record.evalWithG Cat Ev K leg r).2 := by
  simp only [Record.evalWithG]
  cases hx : (evalFrom Cat Ev K leg r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
  | none => exact hid
  | some x =>
      simp only [Option.getD_some]
      have hall := evalFrom_all Cat Ev K leg Q r (r.exprLegs K) r.exprs hnode 0 [] r.exprs (fun _ h => h)
        (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode (evalFrom Cat Ev K leg r (r.exprLegs K) 0 [] r.exprs).length with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **The evaluation of a node has a property** when the island cores of the detached trees, the fixed tensors read at
their outputs and the expansions of `D⁺` of the other nodes have it. -/
theorem evalNode_of (Q : CExpr P.R.signature → Prop) (r : Record) (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode)
    (hisl : ∀ t w c, evalIsland Cat Ev K leg r i t w = some c → Q c)
    (hfix : ∀ t s g c, evalFixed Cat leg r.program i t s g = some c → Q c)
    (hplus : ∀ c, (∀ t w, e ≠ .detached t w) → (∀ t s g, e ≠ .fixed t s g) → (∀ t s g, e ≠ .fixedMap t s g) →
      Cat.nodePlus r.program leg K legs env i e = some c → Q c) :
    ∀ c, evalNode Cat Ev K leg r legs env i e = some c → Q c := by
  intro c h
  cases e
  case detached t w => exact hisl t w c h
  case fixed t s g => exact hfix t s g c h
  case fixedMap t s g => exact hfix t s g c h
  all_goals
    simp only [evalNode] at h
    refine hplus c ?_ ?_ ?_ h
    all_goals (intros; simp)

end SymPlGH.Paper.Section14Record
