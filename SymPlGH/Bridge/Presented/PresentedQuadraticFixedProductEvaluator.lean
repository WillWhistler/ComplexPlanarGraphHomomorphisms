module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductAnnihilatorLift
public import SymPlGH.Core.Finite.FinitePinnedAssignmentSum
/-!
# Exact fixed-product quadratic evaluator

The direct-product coordinates and annihilator rows reduce a fixed
finite abelian group to the fixed-cyclic source.
The program performs this reduction and the radical/primary evaluator
as one standard-TM2 computation. Exactness is stated for the actual
finite-group sum; the source must supply a correctly dimensioned
common-modulus affine system and a quadratic phase table on its
feasible support.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- One fixed standard-TM2 program for the physical finite-product
source. The fixed product presentation, primitive root, and all block
catalog caps are construction-time parameters. -/
noncomputable def fixedProductQuadraticValueProgram
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    (root : P.K)
    (bounds : (p : C.commonModulus.primeFactors) →
      List (ℕ × ℕ)) :
    Program (FixedProductQuadraticNetworkWord P) P.K
      (fixedProductQuadraticNetworkEncoding P)
      P.bitEncoding :=
  (fixedGroupQuadraticValueProgram P
    (fixedCyclicQuadraticNetworkEncoding P)
    C.commonModulus
    (fixedCyclicQuadraticSourcePacket P C.commonModulus
      C.commonPositive root)
    (fun p => root ^ (C.commonModulus /
      (p.val ^ C.commonModulus.factorization p.val)))
    bounds).comp (C.liftQuadraticNetworkProgram P)

/-- The product quadratic value program runs the group quadratic value program on the factors. -/
@[simp] theorem fixedProductQuadraticValueProgram_run
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    (root : P.K)
    (bounds : (p : C.commonModulus.primeFactors) →
      List (ℕ × ℕ))
    (input : FixedProductQuadraticNetworkWord P) :
    (C.fixedProductQuadraticValueProgram P root bounds).run input =
      (fixedGroupQuadraticValueProgram P
        (fixedCyclicQuadraticNetworkEncoding P)
        C.commonModulus
        (fixedCyclicQuadraticSourcePacket P C.commonModulus
          C.commonPositive root)
        (fun p => root ^ (C.commonModulus /
          (p.val ^ C.commonModulus.factorization p.val)))
        bounds).run (C.liftQuadraticNetwork input) := by
  simp [fixedProductQuadraticValueProgram]

end FixedAffineProductPresentation

end SymPlGH.Bridge
