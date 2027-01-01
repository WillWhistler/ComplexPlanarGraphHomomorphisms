module

public import SymPlGH.Evaluation.Odd.Record.TypeLift

/-!
# The lifted letters of the route on the letters of the untyped datum

Sections 13 and 14. The lifted letters of the route (`routeLifted`)
are indexed by the datum letters `2 * names.length` of the names; the untyped datum `C₀` has exactly these letters,
`(C₀.datum f conj).letters`. The layout of a text of `C₀` reads the lifts of its occurrences on the letters of the
untyped datum, so the lifted letters of the route are read there, indexed by `(C₀.datum f conj).letters`
(`routeLiftedU`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The lifted letters of the route on the letters of the untyped datum**: `routeLifted`, indexed by the letters
`(C₀.datum f conj).letters = 2 * names.length` of the untyped datum, the form in which the layout of the text reads the
lifts of its occurrences (`occTwist`, `LiftedLetters.textLayout`). -/
abbrev routeLiftedU {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
    {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
    (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (C₀ : EvenDatumCore K' e names dimOf) :
    LiftedLetters (C.datum f conj) (C₀.datum f conj).letters (Equiv.Perm V) :=
  routeLifted C f conj s

end SymPlGH.Record.Direct
