module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTCosetMergeProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTMergeComposition
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTInduction

/-!
# Source-paid cyclic solvers at every positive fixed modulus

The checked unit and prime-power Smith solvers compose across
coprime factors using a physical CRT coset printer. This yields an
exact standard-TM2 solver for arbitrary dimension-paid systems over
each fixed positive cyclic modulus.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Exact solver at the product of two coprime fixed moduli. -/
noncomputable def cyclicCRTSizedCoprimeSolver
    {m n : ℕ} (hcoprime : m.Coprime n)
    (left : SizedSolver m) (right : SizedSolver n) :
    SizedSolver (m * n) :=
  cyclicCRTSizedSolverOfMergeProgram hcoprime left right
    (crtFramedCosetMergeProgram m n hcoprime)
    (by
      intro cosets hleft hright
      exact crtFramedCosetMergeProgram_run_eq
        m n hcoprime cosets.1 cosets.2
          hleft hright)

/-- Every positive fixed cyclic modulus has a source-paid exact
Smith/CRT solver. The modulus is a program parameter, while the
dimension and sparse rows are input data. -/
noncomputable def cyclicSizedAllPositiveSolver
    (modulus : ℕ) (hpositive : 0 < modulus) :
    SizedSolver modulus :=
  cyclicSizedSolverOfCoprimeComposition
    (fun _m _n _ _ hcoprime left right =>
      cyclicCRTSizedCoprimeSolver hcoprime left right)
    modulus hpositive

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
