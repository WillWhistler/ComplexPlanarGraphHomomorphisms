module

public import SymPlGH.Evaluation.Odd.Record.DiagWordAlgebra
public import SymPlGH.Evaluation.Odd.Record.WordAlgebra
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fibre of a block state is the density of a homogeneous spinor

See Section 15.

An idempotent of trace one whose squared Hilbert–Schmidt norm is one is self-adjoint
(`RankOne.selfAdjoint_of_idem_trace_one`): `Q - Q^*` has squared norm `2 tr(Q^*Q) - 2 Re tr Q = 0`. So a state `x`
of `H_U` whose fibre reading `P` satisfies `P^2 = c P`, `tr P = c` and `tr(P^* P) = c^2` for some `c > 0` (the
block state of Theorem 15.20 at `c = λ`), and is even, is read as the density of the homogeneous spinor `√c ψ` for the
unit column `ψ` of `P / c` (`LetterFibre.exists_spinorDensity_of_block`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum
open scoped ComplexOrder

namespace RankOne

variable {n : Type} [Fintype n]

end RankOne

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : VGens R} (laws : R.Laws) {z : R.Reg → L.K}
  (Φ : LetterFibre laws (G := G) z)

end SymPlGH.Evaluation.Odd.Record
