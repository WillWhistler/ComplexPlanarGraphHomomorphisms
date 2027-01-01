module

public import SymPlGH.Evaluation.Ordinary.Record.LineProbeCharge
public import SymPlGH.Evaluation.Ordinary.ProbeCodeCommute
public import SymPlGH.Evaluation.Ordinary.ProbeTheta
public import SymPlGH.Evaluation.Ordinary.ClassStateCodePass
public import SymPlGH.Evaluation.Structural.CodeMul
public import SymPlGH.Evaluation.Structural.CodeDiagonal
public import SymPlGH.Evaluation.Structural.PointFlip
public import SymPlGH.Evaluation.Ordinary.ProbeStatePerm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacuum test for the states of an ordinary sheet

Lemma 17.8 on an ordinary sheet. The code of the
sheet is natural for the crossing of the pair over a strand (`lift_probeBlock_codePK`), the passage is
natural for the matrix product of the pair and for the reader of the code
(`lift_natMatProd`, `lift_vacPass`), so the strand blocks of the code are a magic array of
orthogonal projections with the identity at the vacuum. A unit state with the transport laws
permutes the code points, fixing the vacuum (`statePerm`); with these blocks it is the data of the
vacuum test (`stateVacTest`). If the closed operator of the test satisfies `B² = k B` (its finite
type), the transport of the state commutes on the code with the transport of every state the probe
passes (`lift_transport_commute_code`). For the compiled lines this gives the commutation of two odd
lines from the finite type of the vacuum test of one of them (`oddTransportsCommute_of_vacTest`).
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
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M)

variable {L hdiag frt}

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
