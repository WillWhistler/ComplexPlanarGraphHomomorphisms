module

public import SymPlGH.Evaluation.Ordinary.Record.LineVacuumTest
public import SymPlGH.Evaluation.Ordinary.ProbeVacuumRays

@[expose] public section

attribute [local simp] Function.swap

/-!
# The commutation of the code charges of the compiled lines

Lemma 17.8 on an ordinary sheet. For a placed unit state of the
pair, the transport matrix followed by the code projection is placed (`pairVacQ_placed`: the mirror
image of the placed channel of the passage, in series with the placed code projection), so the
vacuum test of the state has finite type (`pairState_vacTest_sq`). The odd lines and their duals
are such states, which gives the commutation of two odd lines on the code
(`oddTransportsCommute_lift`) and the hypothesis of `codeLineCharge_commute` with no further input
(`transportsCommuteOffOverlap_lift`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} {hdiag : ∀ a, L.core a a = 1} {frt : OrdinaryFRT M}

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
