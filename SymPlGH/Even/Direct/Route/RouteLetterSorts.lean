module

public import SymPlGH.Even.Direct.Even.EvenRouteCompile
public import SymPlGH.Even.Direct.CupDiagDatum

/-!
# The sorts of the letters of the route

Section 14: over the even datum of the route, the datum letter of the
dual of a letter of the replay is the dual datum letter (`lo_dual`), and a name has one sort in both orientations
(`letterSort_dual`). So the sort of a letter does not change under the dual, the hypothesis of the decorated replay on
the sorts of its labels (`replayDecoOf_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation}

/-- **The sort of a letter of the route does not change under the dual** (Section 14). -/
theorem routeExpansion_letterSort_dual (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
    (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))) (a : Letter) :
    (C.datum f conj).letterSort ((C.routeExpansion f conj rail table).letterOf (dualLetter a)) =
      (C.datum f conj).letterSort ((C.routeExpansion f conj rail table).letterOf a) := by
  show C.inputs.letterSort (C.lo (dualLetter a)) = C.inputs.letterSort (C.lo a)
  rw [C.lo_dual]
  exact (C.letterSort_dual (C.lo a)).symm

end EvenDatumCore

end SymPlGH.Record.Direct
