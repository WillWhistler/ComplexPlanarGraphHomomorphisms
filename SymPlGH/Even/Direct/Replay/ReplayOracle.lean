module

public import SymPlGH.Even.Direct.Replay.ReplayOracleElim
public import SymPlGH.Even.Direct.Compile.CompileCutCaps

/-!
# The oracle of the decorated words of a terminal state

Lemmas 14.34, 14.36 and 14.37. The compiled expression of a
state is the closure of its elimination, the caps of the owner recipes compiled by `capOf` (`compressReplayC`; with
the readers at the cuts of the circles, `cutCapsOf`). Run with the accumulated members of the ports
(`eliminateW`, `closeNodesW`), started at every node with the members of its ports and the oracle values of its word
nodes supplied by the node tables (`nodePorts`, `nodeTurns`), it gives the oracle values of all word nodes of the
compiled expression; compiled after the root program of the text, they are the oracle table `turnsOf` over the
group words of the text layout `layoutOf` (`layout_root`). The nodes and the table are defined for an expression
over any coupon signature with values over any datum (`nodesFrom`, `stateNodesW`, `finalW`, `turnsOf`), and the table
evaluates in any group (`turnsOf_eval_group`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Nodes

variable {L : ExactFieldPresentation} {n : ℕ} {S : CouponSignature n} {R₀ : RecordDatum L} {K : Type} [Field K]
  [StarRing K] (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R₀ AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

/-- The instrumented nodes of a list of vertices, their frames placed after `base` runs. -/
def nodesFrom (p : MacroState) : ℕ → List MacroVertex → List (List (ℕ × Bool) × NodeWG S R₀)
  | _, [] => []
  | base, v :: vs =>
      (v.2, (nodeExprReadsC X NT T progOf addrOf raOf capOf p v, (nodePorts p v).map
        (List.map (AccTerm.shiftFrame base)),
        (nodeTurns p v).map (fun t => (t.1, t.2.map (AccTerm.shiftFrame base))),
        (nodeCarried p v).map fun e => (AccTerm.shiftFrame base e.1, e.2))) ::
      nodesFrom p (base + ((nodePorts p v).map List.length).sum) vs

/-- **The instrumented nodes of a state**: every vertex with its row, its expression, the members of the runs of its
ports, the oracle values of its word nodes and its carried positions, the frames of the runs counted over all
vertices. -/
def stateNodesW (p : MacroState) : List (List (ℕ × Bool) × NodeWG S R₀) :=
  nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p 0 p.1.2.2

/-- The starting nodes with words project to the starting nodes of the drawing. -/
theorem nodesFrom_map (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex),
    (nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base vs).map (mapSnd Prod.fst) =
      vs.map fun v => (v.2, nodeExprReadsC X NT T progOf addrOf raOf capOf p v)
  | _, [] => rfl
  | base, v :: vs => by
      simp only [nodesFrom, List.map_cons, nodesFrom_map p _ vs]

/-- The state nodes with words project to the nodes of the drawing. -/
theorem stateNodesW_map (p : MacroState) :
    (stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p).map (mapSnd Prod.fst) =
      drawingNodes p.1 (nodeExprReadsC X NT T progOf addrOf raOf capOf p) := by
  rw [stateNodesW, nodesFrom_map]
  rfl

/-- **The instrumented compiled expression** of a state: the closure of the instrumented elimination. -/
def finalW (p : MacroState) : NodeWG S R₀ :=
  closeNodesW (progOf p).length
    (eliminateW (segsOf p) (progOf p).length (addrOf p) (entOf p) p.1.ribbonNames.length
      (stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p))

/-- The final node with words is the compressed replay with circle cuts. -/
theorem finalW_fst (p : MacroState) :
    (finalW X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p).1 =
      compressReplayC X NT T progOf addrOf raOf capOf p := by
  rw [finalW, closeNodesW_fst, eliminateW_map, stateNodesW_map]
  rfl

/-- The oracle values compiled after the root program of the text. -/
def layoutTurns (p : MacroState) : List (ℕ × DecoSel R₀ ℕ) × List GroupWordNode :=
  compileTurns (finalW X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p).2.2.1
    ((compressReplayC X NT T progOf addrOf raOf capOf p).rootProgram 0 []).1

/-- **The oracle table of a state**: the offset and the decorated selection of every word node. -/
def turnsOf (p : MacroState) : List (ℕ × DecoSel R₀ ℕ) :=
  (layoutTurns X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p).1

end Nodes

section Layout

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

end Layout

end SymPlGH.Record.Direct
