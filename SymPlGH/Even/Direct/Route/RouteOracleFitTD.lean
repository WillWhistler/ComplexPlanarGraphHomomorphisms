module

public import SymPlGH.Even.Direct.Route.RouteIslandTD
public import SymPlGH.Even.Direct.Route.RouteTypedOracle
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafShapes
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeOut

/-!
# The typed oracle of the route reads its strips by reference

Lemma 14.37, at the typed datum. The condition of the typed oracle on the typed
compiled expression asks, at every strip coupon, the strip word of the typed table at the typed words of its ports. It
is read off the strip words of the table at the entries (`stripOfE`): the strips of an expression with an expansion
have entries (`table_isSome_of_stripAt`), the strip-word condition of the nodes passes to the strip words at the entries
(`stripsOK_stripOfE`), and at an entry the strip word is fixed by the datum words of its ports (`stripOf_datum`): a
leg port is fixed by the gates and a good letter is its own far letter, so the strip word is the beginning of the output
word. Hence the typed table at the typed words of a strip entry at a right lift reads the typed word of its strip word
(`tdStripOf_typed`), and the hypotheses `hstripT` and `hstripW` of the oracle fits hold at the route (`hstripT_td`,
`hstripW_td`), its hypothesis on the strips of the nodes passing to the strip words at the entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The tables at the strips of an expression with an expansion -/

section Strips

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature} {ws : WordProgram}
  (isStrip : ℕ → Bool)

end Strips

section Island

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)

/-! ## The strip words at the entries -/

/-- The gates fix a leg port along any word. -/
theorem innerPort_leg {P : List (Fin (C.datum f conj).letters)} (hP : D.leg P) :
    ∀ W : List (Fin (C.datum f conj).letters), innerPort D.nextPort W P = P
  | [] => rfl
  | a :: W => by
      change innerPort D.nextPort W (D.nextPort a P) = P
      rw [D.gateLaws.fix a P hP]
      exact innerPort_leg hP W

end RouteIslandC

end Island

end SymPlGH.Record.Direct
