module

public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.PassageWord

/-!
# The density of a juxtaposition of states

Theorem 15.20 (the density of a juxtaposition is the product of the
densities).

For opened states `X₁ : [] → v₁`, `X₂ : [] → v₂`, the first right-linear and the second twisted (as
the terms of tree states are), the density of their tensor product is the tensor product of their
densities (`ocomp_oadj_otensor`). The density of a twisted state commutes with left multiplication
(`leftComm_ocomp_oadj`): the twist of a map and the inverse twist of its adjoint cancel.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The density of a twisted map commutes with left multiplication.** -/
theorem leftComm_ocomp_oadj {u v : List (Fin R.letters)} (f : R.OMap u v) {h : R.Perms}
    (hf : R.Twisted laws h (atUnit (R.regAlgebra laws) f)) :
    R.LeftComm laws (ocomp laws f (oadj laws f)) := by
  intro x
  have ht := (hf.mul (R.twisted_adj laws hf))
  rw [mul_inv_cancel] at ht
  have e := ht x
  rw [laws.slotAction_one, Matrix.one_mulVec] at e
  simp only [ocomp, atUnit_compNode, atUnit_oadj]
  exact e.symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
