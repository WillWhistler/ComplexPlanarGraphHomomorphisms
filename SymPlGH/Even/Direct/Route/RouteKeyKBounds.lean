module

public import SymPlGH.Even.Direct.Route.RouteHandleRouteL

/-!
# The bound of the ports at the route is positive

Lemma 14.37: the bound of the ports at the route (`RouteIslandC.keyK`) bounds the ports of the
island cores (`RouteIslandC.k_le_keyK`), so it is at least one (`RouteIslandC.one_le_keyK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Keys

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {TR : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table TR NT states) (railT : Letter → Bool)

/-- **The bound of the ports at the route bounds the ports of the island cores.** -/
theorem k_le_keyK : D.K ≤ D.keyK railT := by
  unfold keyK
  omega

/-- **The bound of the ports at the route is at least one.** -/
theorem one_le_keyK : 1 ≤ D.keyK railT :=
  D.one_le_K.trans (D.k_le_keyK railT)

end RouteIslandC

end Keys

end SymPlGH.Record.Direct
