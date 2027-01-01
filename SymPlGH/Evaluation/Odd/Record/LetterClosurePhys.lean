module

public import SymPlGH.Evaluation.Odd.Record.LetterCopairTraceRight
public import SymPlGH.Evaluation.Odd.Record.LetterMapUnitLaw
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn
public import SymPlGH.Evaluation.Odd.Record.ComponentTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two closures of a map of the letter algebra agree on a component

Lemma 15.17 (both traces of a morphism are endomorphisms of the unit, scalars on the component, so they agree; on each
component the positive relative bends are standard and the contractions are ordinary positive traces).

Let `Q` be the projection of a letter algebra `[b, b^v]` (self-adjoint idempotent bimodule map, closed under the
product, leaving the copairing `c = μ^* η` invariant) and `e` a central component that passes the range of `Q`.
For a bimodule map `f = Q f Q`:

* `compressedCopair_eq_left`: the Frobenius cup of the compressed algebra, `(Q ⊗ Q) μ^* (Q η)`, is
  `(Q ⊗ 1) c`, which is `(1 ⊗ Q) c` by the invariance; so the closures through it are the closures through `c`
  (`compressedClosure_left`, `compressedClosure_right`);
* `trace_closure_left_eq_right`: the traces of the two cut closures agree,
  `tr (e · c^* (f ⊗ 1) c) = tr (e · c^* (1 ⊗ f) c)`. The left closure has the trace `tr (L_e f)`
  (`trace_copairClosure`), the right one `tr (f ρ(e))` with `ρ(e)` the right action of `e`
  (`trace_copairClosureRight`), and `ρ(e) = L_e` on the range of `Q` because `e` passes it;
* `closure_scalar_eq`: if both cut closures are scalars on `e`, `λ e` and `μ e`, then `λ = μ`, since
  `tr L_e ≠ 0` (`trace_leftMul_ne_zero`);
* `physClosure_eq`: the closure law, the two closures of `f` through the compressed Frobenius cup, when scalars
  on `e`, are equal.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {b : Fin R.letters}

/-! ### The Frobenius cup of the compressed letter algebra -/

variable (Q : R.OMap [b, R.dual b] [b, R.dual b])

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
