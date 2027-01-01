module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairPass

/-!
# The actions of a vacuum on the right of a pair word by nested caps

Lemma 15.17 (the pair words and their coordinate pairings), Lemma 15.17
(the right action and the action turned by the passage).

A vacuum acts on a pair word `[x, y]` from the right by a contraction `K` of `[x, y] ++ host` back to the pair
(`RecordVacua.cableRight`), and from the left by first passing its host through the pair by the cable of its passages
and then contracting (`RecordVacua.cableLeft`). These are bimodule maps, realized physically with their adjoints when
the contraction is and the vacuum is physical (`obimod_cableLeft`, `OPhys.cableLeft` and their right forms).

On the pair `[d, dᵛ]` and a host of four copies of `[d, dᵛ]` on its right, the contraction
(`RecordDatum.pairContractRight`) caps the second letter of the pair against the first letter of the host, inside the
cap of the first letter of the pair against the second letter of the host, joins the two halves of the host by the
caps of their adjacent letters, and keeps the third letter of the host and the last one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws)

/-- **The right action of a vacuum on a pair word by a contraction** of `[x, y] ++ host` to the pair. -/
def cableRight (v : X.V) (x y : Fin R.letters) (K : R.OMap ([x, y] ++ X.host v) [x, y]) :
    R.OMap ([x, y] ++ X.host v) [x, y] :=
  K

/-- **The left action of a vacuum on a pair word by the cable and a contraction**: the host passes the pair by the
cable of its passages, then `[x, y] ++ host` is contracted to the pair. -/
def cableLeft (v : X.V) (x y : Fin R.letters) (K : R.OMap ([x, y] ++ X.host v) [x, y]) :
    R.OMap (X.host v ++ [x, y]) [x, y] :=
  ocomp laws K (X.vcable v [x, y])

variable {X}

end RecordVacua

namespace RecordVacua

variable {X : RecordVacua laws}

end RecordVacua

end RecordDatum

namespace OPhys

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ} {PF : PhysicalFrame R q}
  {CL : RecordCodeLegs R laws q} (C : PhysicalClosure PF laws CL)
include C

/-- **The left action of a vacuum on a pair word by the cable is realized physically with its adjoint** when the
vacuum and the contraction are. -/
theorem cableLeft {X : RecordDatum.RecordVacua laws} (hX : X.PhysVacua PF) (v : X.V) (x y : Fin R.letters)
    {K : R.OMap ([x, y] ++ X.host v) [x, y]} (hK : OPhys laws PF K) : OPhys laws PF (X.cableLeft v x y K) :=
  OPhys.ocomp C hK (RecordDatum.RecordVacua.ophys_vcable C hX v _)

end OPhys

end SymPlGH.Evaluation.Odd.Record
