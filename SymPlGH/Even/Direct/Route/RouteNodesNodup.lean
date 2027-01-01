module

public import SymPlGH.Even.Direct.Replay.ReplayOracle
public import SymPlGH.Even.Direct.Compile.CompileTerminal
public import SymPlGH.Even.Direct.Replay.ReplayRespell

/-!
# The ports of the nodes of a terminal state are distinct

See Section 14. The rows of the instrumented nodes of a state are the rows of its vertices
(`stateNodesW_map`); at a terminal state they list the two ends of every ribbon once (`ports_perm_bothEnds`), so the
ports of the nodes are distinct (`stateNodesW_ports_nodup`), the premise `hnd` of the compatibility of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {n : ℕ} {S : CouponSignature n} {R₀ : RecordDatum L} {K : Type} [Field K]
  [StarRing K]
  (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R₀ AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

/-- Mapping the second components keeps the flattened rows. -/
theorem flatMap_fst_map_mapSnd {β γ : Type} (f : β → γ) :
    ∀ l : List (List (ℕ × Bool) × β), (l.map (mapSnd f)).flatMap Prod.fst = l.flatMap Prod.fst
  | [] => rfl
  | _ :: l => by
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, flatMap_fst_map_mapSnd f l]

/-- **The ports of the instrumented nodes of a terminal state are distinct.** -/
theorem stateNodesW_ports_nodup {p : MacroState} (hT : TerminalState T p) :
    ((stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p).flatMap Prod.fst).Nodup := by
  rw [← flatMap_fst_map_mapSnd Prod.fst, stateNodesW_map]
  have e : (drawingNodes p.1 (nodeExprReadsC X NT T progOf addrOf raOf capOf p)).flatMap Prod.fst =
      p.1.2.2.flatMap Prod.snd := by
    unfold drawingNodes
    rw [List.flatMap_map]
  rw [e]
  exact (ports_perm_bothEnds hT.wellFormed hT.opposite).nodup_iff.mpr (nodup_bothEnds hT.wellFormed.names)

end SymPlGH.Record.Direct
