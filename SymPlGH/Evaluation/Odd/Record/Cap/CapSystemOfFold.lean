module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapReadout
public import SymPlGH.Evaluation.Odd.Record.JoinTop

/-!
# The vector of the cap system is right-linear

Lemma 15.24 (`D u` and `D v` are computed along the two trees, which may use different bases of one space; the cap
system along its own tree, read in the labels by $\langle P e_i, g_j\rangle = \langle e_i, g_j\rangle$; the
coordinate of a projected ambient vector is $G^{-1}B^*e_i$).

The readout of the vector tables of the labels at the cap system takes the vector `Π c^*` of the cap system on the
selected pieces as a right-linear vector: `c^*` is the adjoint of the term of the cap system, a right-linear map
(`rightLinVec_costateVec`), and the projection onto the selected pieces is a bimodule map
(`rightLinVec_costateVecs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- **The vector `c^*` of the cap system is right-linear.** -/
theorem rightLinVec_costateVec (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    R.RightLinVec laws (V.costateVec x U hU) := by
  unfold costateVec
  have key : ∀ (w' : List (Fin R.letters)) (h : x.word = w'),
      R.RightLinVec laws (atUnit (R.regAlgebra laws)
        (oadj laws (ocast R h rfl (termOf R laws x.caps x.capLabels)))) := by
    intro w' h
    subst h
    rw [atUnit_oadj]
    exact RecordDatum.rightLin_adj laws (R.term_rightLin laws x.caps x.capLabels)
  exact key _ hU.symm

end VerShared

namespace VerificationData

open VerShared (costateVec)

/-- **The vector `Π c^*` of the cap system on the selected pieces is right-linear.** -/
theorem rightLinVec_costateVecs (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    R.RightLinVec laws (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) * V.costateVec x U hU) :=
  RightLin.mul (V.obimod_pieceProj U).2.2 (V.rightLinVec_costateVec x U hU)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
