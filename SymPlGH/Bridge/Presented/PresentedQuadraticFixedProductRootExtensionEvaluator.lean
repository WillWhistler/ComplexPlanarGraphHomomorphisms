module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductFieldMapSemantic
public import SymPlGH.Bridge.Presented.PresentedGroupCopyFixedCyclotomicExtension
public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Bridge.Challenge.ChallengeFramedEvaluator
/-!
# Fixed-root extension for the fixed-product quadratic evaluator

When the original presented field lacks a primitive root of the
fixed common modulus, adjoin it once. A source-paid field map sends
the quadratic table to the extension, the fixed-product
machine evaluates it there, and a fixed rational-linear retraction
returns the exact value in the original field. The construction and
all machine parameters are independent of the input word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- Costed evaluation through one fixed algebraic field extension.
The caller chooses a primitive root and a checked block-cap family in
the extension field. -/
noncomputable def fixedProductQuadraticExtensionValueProgram
    {d : ℕ} (P Q : Presentation d)
    [BEq Q.K] [LawfulBEq Q.K] [DecidableEq Q.K]
    (old : P.K →ₐ[ℚ] Q.K)
    (root : Q.K)
    (bounds : (p : C.commonModulus.primeFactors) →
      List (ℕ × ℕ)) :
    Program (FixedProductQuadraticNetworkWord P) P.K
      (fixedProductQuadraticNetworkEncoding P)
      P.bitEncoding :=
  (rationalLinearProgram Q P
    (fieldEmbeddingRetraction P Q old)).comp
      ((C.fixedProductQuadraticValueProgram Q root bounds).comp
        (fixedProductQuadraticFieldMapProgram P Q old))

/-- The extension value program retracts the value computed over the extension field. -/
@[simp] theorem fixedProductQuadraticExtensionValueProgram_run
    {d : ℕ} (P Q : Presentation d)
    [BEq Q.K] [LawfulBEq Q.K] [DecidableEq Q.K]
    (old : P.K →ₐ[ℚ] Q.K)
    (root : Q.K)
    (bounds : (p : C.commonModulus.primeFactors) →
      List (ℕ × ℕ))
    (input : FixedProductQuadraticNetworkWord P) :
    (C.fixedProductQuadraticExtensionValueProgram P Q old
      root bounds).run input =
      fieldEmbeddingRetraction P Q old
        ((C.fixedProductQuadraticValueProgram Q
          root bounds).run
          (fixedProductQuadraticFieldMap P Q old input)) := by
  simp [fixedProductQuadraticExtensionValueProgram]

end FixedAffineProductPresentation

end SymPlGH.Bridge
