module

public import SymPlGH.Even.Direct.Route.RouteKeptExpansion

/-!
# An expression of the route expands at the kept table

Lemma 14.37.

An expression whose leaves have their output words among the words of the leaves (`LeafNodesAt`) and which expands at
the table of the route expands at the kept table of the data of the island cores (`RouteIslandC.expandVars_keptTable`):
the premise `hc` of the data of the core leaves at the route (`RouteIslandC.expandVars_keptTable_some`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Kept

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)

/-- **An expression whose leaves have their output words among the words of the leaves and which expands at the table
of the route expands at the kept table** (`expandVars_keptTable`). -/
theorem expandVars_keptTable_some (railT : Letter → Bool) (ws : WordProgram) (c : CExpr (C.datum f conj).signature)
    (h : LeafNodesAt D.leafL D.Zs ws c)
    (he : ∃ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars (C.routeExpansion f conj railT table) ws c = some (E, ps)) :
    ∃ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars (C.routeExpansion f conj railT D.keptTable) ws c = some (E, ps) := by
  rw [D.expandVars_keptTable railT ws c h]
  exact he

end RouteIslandC

end Kept

end SymPlGH.Record.Direct
