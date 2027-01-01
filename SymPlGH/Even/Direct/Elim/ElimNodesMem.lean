module

public import SymPlGH.Even.Direct.Replay.ReplayLiveFinal

/-!
# The instrumented node of every vertex

See Lemma 14.34. Every vertex of a list has its instrumented node among the instrumented nodes
of the list, with its row, its node with its frames moved past some base, and its starts (`mem_nodesFromM_of_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Nodes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks)

/-- **Every vertex has its instrumented node among the instrumented nodes**, its frames moved past some base. -/
theorem mem_nodesFromM_of_mem (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex) (v : MacroVertex), v ∈ vs →
    ∃ b, (v.2, (substW (AccTerm.shiftFrame b)
        (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v), nodeMarks p v)) ∈
      nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p base vs
  | _, [], _, h => absurd h List.not_mem_nil
  | base, u :: vs, v, h => by
      rcases List.mem_cons.mp h with rfl | h
      · refine ⟨base, ?_⟩
        simp only [nodesFromM, nodesFrom, List.zipWith_cons_cons]
        exact List.mem_cons_self
      · obtain ⟨b, hb⟩ := mem_nodesFromM_of_mem p _ vs v h
        refine ⟨b, ?_⟩
        simp only [nodesFromM, nodesFrom, List.zipWith_cons_cons] at hb ⊢
        exact List.mem_cons_of_mem _ hb

end Nodes

end SymPlGH.Record.Direct
