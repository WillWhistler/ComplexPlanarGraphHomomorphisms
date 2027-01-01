module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicZeroBranches

/-!
# Construction-time primary caps for a fixed cyclic modulus

A primitive root of the fixed modulus supplies every projected
prime-power root. The block evaluator therefore admits one
finite cap list per prime before the network input is read.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core
open FiniteNetworkCyclicSmith
open scoped Classical

variable {d : ℕ} (P : Presentation d)
  (modulus : ℕ) (root : P.K)

/-- Every projected prime-power root has the required order bound. -/
theorem fixedCyclicPrimaryRoot_pow_eq_one
    (hroot : IsPrimitiveRoot root modulus)
    (p : modulus.primeFactors) :
    (root ^ (modulus /
      (p.val ^ modulus.factorization p.val))) ^
      (p.val ^ modulus.factorization p.val) = 1 := by
  let primaryModulus := p.val ^ modulus.factorization p.val
  have hdiv : primaryModulus ∣ modulus :=
    Nat.ordProj_dvd modulus p.val
  calc
    (root ^ (modulus / primaryModulus)) ^ primaryModulus =
        root ^ ((modulus / primaryModulus) * primaryModulus) := by
          rw [pow_mul]
    _ = root ^ modulus := by rw [Nat.div_mul_cancel hdiv]
    _ = 1 := hroot.pow_eq_one

/-- The cap list is a fixed construction-time choice. It depends on
the presentation, modulus, field embedding and root, never on the
input network. -/
theorem exists_fixedCyclicQuadraticCapsExact
    (embedding : P.K →+* ℂ)
    (hroot : IsPrimitiveRoot root modulus) :
    ∃ bounds : (p : modulus.primeFactors) → List (ℕ × ℕ),
      FixedGroupQuadraticCapsExact P modulus
        (fun p => root ^ (modulus /
          (p.val ^ modulus.factorization p.val)))
        bounds embedding := by
  exact exists_fixedGroupQuadraticCapsExact P modulus
    (fun p => root ^ (modulus /
      (p.val ^ modulus.factorization p.val))) embedding
    (fixedCyclicPrimaryRoot_pow_eq_one P modulus root hroot)

end SymPlGH.Bridge
