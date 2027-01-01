/-
Adapted from `planar-homomorphisms-lean/PlanarHom/EndpointUnaryGauge.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import PlanarHom.RectangularNormalizedMomentPrograms

/-! compatibility for literal endpoint decoration. The needed compiler is
the same-unary specialization; both loop incidences are retained by the proved
endpoint program. No unsupported different-unary compiler is asserted. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace PlanarHom.EndpointUnaryGauge
open Complexity Complexity.MixedCode FiniteLanguageAliases
variable {C R : Type} [CommSemiring R]

def decorated (M : Matrix C C R) (a b : C → R) : Matrix C C R :=
  fun i j=>a i*M i j*b j

variable {K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension bt ut : ℕ}

def sameReduction (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (w : C → K)
    (old : Fin bt) (unary : Fin ut) :
    PromisePolyTimeTuringReduction
      (evaluationProblem basis (appendOne M (decorated (M old) (U unary) (U unary))) U w)
      (evaluationProblem basis M U w) := by
  change PromisePolyTimeTuringReduction
    (evaluationProblem basis
      (appendOne M (EndpointUnarySource.unaryGauge (M old) (U unary))) U w)
    (evaluationProblem basis M U w)
  simpa only [pow_zero,mul_one] using
    EndpointUnarySource.gaugeMomentOneQueryReduction basis M U w old unary unary 0

end PlanarHom.EndpointUnaryGauge
