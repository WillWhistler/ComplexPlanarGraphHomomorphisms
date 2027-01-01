module

public import SymPlGH.Even.Direct.Even.EvenRouteDatum
public import SymPlGH.Evaluation.Odd.Record.ReaderPrincipal

/-!
# The even record datum of the route reads its principal slots

Lemmas 14.35 and 15.17: the even record datum of the route has the default reader systems, the readers at the slots of
the sort of each letter, so its letters read their principal slots.

* `EvenDatumCore.principalReaders`: the instance at the datum of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation}

/-- The even record datum of the route reads its principal slots (the readers at the slots of one sort). -/
instance principalReaders (f : ℂ → L.K) (conj : L.K →+* L.K) : (C.datum f conj).PrincipalReaders :=
  C.complexData.principalReaders_lift L f conj

end EvenDatumCore

end SymPlGH.Record.Direct
