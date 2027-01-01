module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.StartBlocks
public import SymPlGH.Evaluation.Odd.States.CapSteps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The witness steps are positive cap steps

At the `t`-th cap the step state `S_t(z)` (the step template read at `(z, z)`) has the reduced
operator `M_z` on the capped pair (`stepM`). Read in `ℂ` through an embedding turning `σ` into complex
conjugation:
* the comparison template has the value `tr(M_a M_b)` (`stepCompare_eq`);
* the test template has the value `‖S_{t+1}(z)‖²`, which vanishes exactly when `S_{t+1}(z) = 0`;
* `S_{t+1}(z) = 0` exactly when `Σ_{x, y} M_z(x x, y y) = 0`, a function of `M_z` (`stepState_succ_eq_zero_iff`);
* `M_z = 0` exactly when `S_t(z) = 0` (`stepM_eq_zero_iff`).
The layers carry no checks (`chk_compiledLayersS`), so every cap of the witness is an identity cap.
So with the kernel condition R1, the operation and its preservation facts, the step is a
`PositiveCapStep`, and the cap rule facts `CapStepFacts` follow (`capStepFacts_of_positive`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix PlanarCounting.Statement
open SymPlGH.Evaluation.Odd.Overlap SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Summation SymPlGH.Core

section NoChecks

variable {m R D : ℕ} [NeZero R] [NeZero D] (idLetter : Fin m)
  {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tab : Fin R → Config D → Fin m × ZMod 2)

end NoChecks

section StepPositive

variable {m R D : ℕ} [NeZero R] [NeZero D] [NeZero m]
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)
  (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K) (tab : Fin R → Config D → Fin m × ZMod 2) (σ : L.K →+* L.K)

/-- The step state after `t` caps, read at a tuple. -/
def stepState (Ls : List (LayerT m R)) (t : ℕ) (a : List (Fin D)) : List (Fin d) → L.K :=
  stateOf par ((stateT idLetter Ls t).map (refMove T tab (a, a)))

/-- The width of the step state. -/
def stepW (Ls : List (LayerT m R)) (t : ℕ) : ℕ := widthOutT (stateT idLetter Ls t) 0

variable (hid : T idLetter = 1)
include hid

variable (ι : L.K →+* ℂ) (hι : ∀ x, ι (σ x) = star (ι x))
include hι

end StepPositive

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
