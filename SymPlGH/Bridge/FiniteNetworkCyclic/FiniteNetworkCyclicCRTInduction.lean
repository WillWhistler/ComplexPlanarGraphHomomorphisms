module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithSizedTraceReplayCorrect
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedUnitSolver
public import Mathlib.Data.Nat.Factorization.Induction

/-!
# Factorization interface for fixed-modulus cyclic solvers

Mathlib's coprime prime-power induction reduces every positive fixed
modulus to the checked unit and prime-power solver cases and one
binary coprime solver-composition operation.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- A costed solver composition for coprime positive moduli extends
the checked prime-power solvers to every positive fixed modulus. -/
noncomputable def cyclicSizedSolverOfCoprimeComposition
    (combine : ∀ (m n : ℕ), 1 < m → 1 < n →
      m.Coprime n →
      SizedSolver m → SizedSolver n → SizedSolver (m * n))
    (modulus : ℕ) (hpositive : 0 < modulus) :
    SizedSolver modulus :=
  (Nat.recOnPosPrimePosCoprime
    (motive := fun number => 0 < number → SizedSolver number)
    (fun p exponent hp hexponent _ =>
      cyclicSizedPrimePowerSolver p exponent hp hexponent)
    (fun hzero => False.elim (Nat.lt_irrefl 0 hzero))
    (fun _ => cyclicSizedUnitSolver)
    (fun m n hm hn hcoprime left right _ =>
      combine m n hm hn hcoprime
        (left (by omega)) (right (by omega)))
      modulus) hpositive

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
