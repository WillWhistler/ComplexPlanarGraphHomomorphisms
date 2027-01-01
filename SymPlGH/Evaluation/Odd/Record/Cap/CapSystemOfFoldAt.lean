module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapSystemOfFold
public import SymPlGH.Evaluation.Odd.Record.JoinLabelsAt

/-!
# The vector of the cap system is right-linear, at a member

Lemma 15.24 (the cap system along its own tree, read in the labels by
$\langle P e_i, g_j\rangle = \langle e_i, g_j\rangle$).

At a member `C` of the phase calculation over an abstract action, the vector `Π c^*` of the cap system on the selected
pieces is right-linear (`PhaseComp.rightLinVec_costateVecs`): `c^*` is right-linear
(`VerShared.rightLinVec_costateVec`), and the projection onto the selected pieces at the member is a bimodule
map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} (C : PhaseComp A)

/-- **The vector `Π c^*` of the cap system on the selected pieces at a member is right-linear.** -/
theorem rightLinVec_costateVecs (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    R.RightLinVec laws (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) *
      VerShared.costateVec (V := V) x U hU) :=
  RightLin.mul (obimod_ocut C.comp_central (V.obimod_readerWord U)).2.2 (V.rightLinVec_costateVec x U hU)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
