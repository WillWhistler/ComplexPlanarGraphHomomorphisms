module

public import SymPlGH.Problem.OneShoreAmplitudeLift
public import SymPlGH.Problem.Public.PublicBlockTransposeQueries

/-!
# Simultaneous removal of both Laurent amplitudes

Both shores read the same quotient block. The forward directions use
the two admissible multiplicities in sequence. The reverse directions
use independent regular Laurent samples and a single jointly paid
specialization of the source.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (PublicFiniteQuery MultiplicityFibre AdmissibleProfileMultiplicity
  amplitudeWithLevel multiplicityAmplitude)

variable {F : ExactFieldPresentation} {l r nL nR h c d : ℕ}
    {Left : Fin c → Type} {Right : Fin d → Type}
    [∀ i, Fintype (Left i)] [∀ i, Fintype (Right i)]
    (L : LeftAmplitudeChart F l nL h Left) (R : LeftAmplitudeChart F r nR h Right)
    (core : Fin c → Fin d → F.K)
variable {mL mR : ℕ} (νL : Fin nL → ℕ) (νR : Fin nR → ℕ)
    (copiesL : Fin mL ≃ Σ i, MultiplicityFibre L.level νL i)
    (copiesR : Fin mR ≃ Σ j, MultiplicityFibre R.level νR j)

/-- Both original physical shores have their own amplitude bases. -/
def pairedAmplitudePresentation (baseL : Fin nL → F.K) (baseR : Fin nR → F.K) :
    Presentation l r :=
  L.amplitudePresentation (fun y => (R.colours y).1)
    (fun y => amplitudeWithLevel R.level R.torsion baseR (R.colours y).1 (R.colours y).2)
    core baseL

/-- The common quotient kernel is expanded by independent left and
right copies of each torsion label. -/
def pairedLiftPresentation : Presentation mL mR :=
  L.liftPresentation (fun y => (copiesR y).1)
    (fun y => multiplicityAmplitude R.level νR R.torsion (copiesR y).1 (copiesR y).2)
    core νL copiesL

end SymPlGH.TwoSorted
