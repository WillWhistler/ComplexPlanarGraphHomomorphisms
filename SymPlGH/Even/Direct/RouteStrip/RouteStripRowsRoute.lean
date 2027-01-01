module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripRowsLab
public import SymPlGH.Even.Direct.Route.RouteMirrorLabelsFull

/-!
# The rows of a word subdivision of the route and of its child

See Lemmas 14.34, 14.32 and 14.37, read in the labelled frame of
Lemmas 13.25 and 13.27.

Over the expansion of the datum with mirrors and unread rail caps of the whole table of the route, two consistent
labellings of a node with the same codes at its variables and the same turns at its word coordinates are equal
(`RouteIslandC.labels_eq_mirror_route`). So at the route the rows of a word subdivision and of its child are related
by `RouteStripRows` from the expansion of the subdivision and the turns of an oracle fitting it
(`RouteIslandC.routeStripRows_route`, from `routeStripRows_of_expand_turns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  {q : ℕ} {CL : RecordCodeLegs (TD.datum f conj) laws q}
  {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
  {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = (C.datum f conj).readerCount a}
  {d : ℕ} {code : (TD.datum f conj).Perms ↪ Fin d} {hr : ∀ a, (C.datum f conj).readerCount a ≤ d}
  {K : LoopCaps (TD.datum f conj) laws (routeLifted TD f conj s) (routeSignatureM C f conj) (routeMatM C f conj) B}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ}
  {mv : (TD.datum f conj).Perms → Equiv.Perm V → TSel (C.datum f conj).readerCount →
    TSel (C.datum f conj).readerCount}
  {N : ℕ} {Wk : CoreWalk (TD.datum f conj) (routeSignatureM C f conj) (Equiv.Perm V) d' mv (Fin N → Fin q)}
  {Ev : CoreEval Wk M hsize Λ val}
  {ok : Equiv.Perm V → Fin M.blocks → Prop} {Dz : (Fin N → Fin q) → Prop} {op : Fin q → Fin q → Fin q → Fin q}

set_option hygiene false in
/-- The expansion of the datum with mirrors and unread rail caps of the whole table of the route. -/
local notation "𝕏" => datumExpansionAt (R := (C.datum f conj).withMirrors) C.lo
  (C.lo_dual_datum (f := f) (conj := conj)) rail (mirrorTable (R := C.datum f conj) C.lo table)

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (hU : ∀ l u v e', table l u v = some e' → Expr.Untwisted (routeLifted TD f conj s).σ e')

end RouteIslandC

end Route

end SymPlGH.Record.Direct
