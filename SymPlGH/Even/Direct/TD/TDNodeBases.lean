module

public import SymPlGH.Even.Direct.TD.TDFrameTwists

/-!
# The frames of the instrumented nodes from their bases

See Lemma 14.34. The instrumented nodes of a list of vertices number the frames of their runs
one node after the other: the node `n` has the row of its vertex and the members of its runs with their frames moved
past the base of the node (`nodeBase`), after the base of the list (`nodesFrom_getElem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

/-- **The node `n` of the instrumented nodes** has the row of the vertex `n` and the members of its runs with their
frames placed after the base of the list and the base of the node. -/
theorem nodesFrom_getElem (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex) (n : ℕ) (hn : n < vs.length),
    ∃ x ∈ nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base vs,
      x.1 = (vs[n]'hn).2 ∧
        x.2.2.1 = (nodePorts p (vs[n]'hn)).map (List.map (AccTerm.shiftFrame (base + nodeBase nodePorts p vs n)))
  | _, [], _, hn => absurd hn (Nat.not_lt_zero _)
  | base, v :: vs, 0, _ => ⟨_, List.mem_cons_self, rfl, by simp [nodeBase_zero]⟩
  | base, v :: vs, n + 1, hn => by
      obtain ⟨x, hx, h1, h2⟩ := nodesFrom_getElem p (base + ((nodePorts p v).map List.length).sum) vs n
        (by simpa using hn)
      refine ⟨x, List.mem_cons_of_mem _ hx, h1, ?_⟩
      rw [h2, nodeBase_succ, Nat.add_assoc]
      rfl

end SymPlGH.Record.Direct
