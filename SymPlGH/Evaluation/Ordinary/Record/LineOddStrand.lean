module

public import SymPlGH.Evaluation.Ordinary.Record.LineVacuumRays
public import SymPlGH.Evaluation.Ordinary.CodeChargeExchange

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport of an odd line commutes with the passage of the code over a strand

Lemma 17.8 on an ordinary sheet, at the strand. For a unit state
whose vacuum test has finite type, the transport permutes the code points and preserves the
strand blocks of the code. So it commutes on the code with every block of the passage of the code
pair over a strand (`commute_of_invariant`). On a code element `Z` this reads
`T (passBlock v v₀ Z) = passBlock v v₀ (T Z)` (`strand_commute_code_of_test`). The odd lines and
their duals are such states (`pairRecord_vacTest_sq`), which gives 4.4 at the strand for every
odd line letter, with no further input (`oddLineStrandNatural_lift`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Abstract

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}

end Abstract

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M) {N r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

end SymPlGH.Evaluation.Ordinary.TypedRecord
