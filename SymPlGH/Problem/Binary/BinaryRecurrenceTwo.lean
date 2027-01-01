module

public import SymPlGH.Problem.Binary.BinaryVanishingDegree

/-!
# The Boolean order-two recurrence and rank-two GH exclusion

`InBinaryRecurrenceTwo` is the `t = 2` case of the recurrence in
Cai–Fu–Guo–Williams Definition 2.16, with an explicitly supplied
phase satisfying `phase² = -1`. The canonical coordinates of a
binary-power signature give the binomial coefficients of its
generating polynomial. Solving the bounded recurrence factors that
polynomial by `(1 + phase·X)^(n-1)`. At a degree with nonvanishing
active twin-class moments, this contradicts the rank-two GH
multiplicity bound when there are at least two active classes.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open Polynomial SymPlGH.Statement
variable {K : Type} [Field K]

/-- The value of a binary signature at the canonical assignment with
`k` one-ports. -/
def binarySignatureCoordinate
    (f : Statement.Signature K 2) (k : ℕ) : K :=
  f.table (binaryCanonicalAssignment f.arity k)

/-- Symmetry means that table entries depend only on Hamming weight. -/
def IsBinarySymmetric (f : Statement.Signature K 2) : Prop :=
  ∀ x y, binaryOneCount x = binaryOneCount y →
    f.table x = f.table y

/-- CFGW Definition 2.16 at `t = 2`, with a supplied phase. -/
def InBinaryRecurrenceTwo
    (phase : K) (f : Statement.Signature K 2) : Prop :=
  IsBinarySymmetric f ∧
    ∀ k : ℕ, k + 2 ≤ f.arity →
      phase ^ 2 * binarySignatureCoordinate f (k + 2) +
        2 * phase * binarySignatureCoordinate f (k + 1) +
        binarySignatureCoordinate f k = 0

/-- A binary power signature is symmetric. -/
theorem isBinarySymmetric_binaryPowerSignature
    {I : Type} [Fintype I]
    (alpha beta coefficient : I → K) (n : ℕ) :
    IsBinarySymmetric
      (binaryPowerSignature alpha beta coefficient n) := by
  intro x y h
  exact binaryPowerSignature_symmetric
    alpha beta coefficient n x y h

end SymPlGH.GHStatement
