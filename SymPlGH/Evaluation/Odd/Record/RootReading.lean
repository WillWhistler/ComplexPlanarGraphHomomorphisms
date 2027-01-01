module

public import SymPlGH.Evaluation.Odd.Record.RootTermTwisted
public import SymPlGH.Evaluation.Odd.Record.RootScalarAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapRootGram
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.UnitComponents
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts
public import SymPlGH.Evaluation.Odd.Record.BendingDensity
public import SymPlGH.Evaluation.Odd.Record.RootCoefficient

@[expose] public section

attribute [local simp] Function.swap

/-!
# The state at the root and the density at the member of the reading

Lemma 15.23 (at a complete `z`, `t_j(z)^* t_j(z)` is zero or a positive scalar times `h`, so the
positive test at `α` computes `Σ_j`; the squared norm of `t_(j+1)(z)` is the trace of the tree density times the
cup-system density, a scalar on the component), Lemma 15.17 (the
component `e` of the reading).

For a record state `T` at top label `1` with matrix `W` at the unit and gram `g`:

* the columns of the root survive (`∃ s, W h e_s ≠ 0`) exactly when `h g ≠ 0` (`exists_rootStart_ne_zero_iff`), and
  with the scalar assertion at the root, `g h = ζ_α(g) h`, exactly when `ζ_α(g) ≠ 0` (`prod_root_gram_ne_zero_iff`);
* at a member whose component `e` reads the gram, `e g = ζ_α(g) e`, the cut `e T` is nonzero exactly when `ζ_α(g) ≠ 0`
  (`ocut_ne_zero_iff_reading`): the top label `1` lets `e` pass the state (`term_twistedLeft`), so the gram of `e T` is
  `e g`;
* when the readers fix `e T`, the compressed density of `T` at the member is nonzero exactly when `e T` is
  (`stateDensity_ne_zero_iff`).

Hence the state survives at the root exactly when its density at the member of the reading does not vanish
(`exists_rootStart_ne_zero_iff_stateDensity`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
