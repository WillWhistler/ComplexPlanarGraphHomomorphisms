module

public import SymPlGH.Problem.Binary.BinaryRecurrenceTwo
public import SymPlGH.Problem.Binary.BinaryMarkedSignature
public import SymPlGH.Problem.Two.TwoColumnFactorMoments
public import SymPlGH.Problem.Twin.TwinMomentFiniteCheck
public import SymPlGH.Problem.Ising.IsingCanonicalClassCardinality
/-!
# Exceptional Boolean shapes at a rank-two GH witness

The rank-two step reduces the local exclusions in
Cai–Fu–Guo–Williams Theorem 8.1 to four concrete shapes: a sum of at most
two binary tensor powers in a changed basis, a coordinate-marked tensor
in an invertible changed basis, a high phase-linear multiplicity, or an
order-two recurrence. The multiplicity condition includes scalar multiples
of the literal vanishing symmetrizations. This file packages the exclusions at one degree selected by
the simultaneous twin-moment window. It does not assert the external
classification theorem or identify its tractable families with these
normal forms; those implications are separate inputs to the hardness
argument.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open Polynomial
open SymPlGH.Statement
open SymPlGH.Problem.Holographic

variable {K : Type} [Field K]

/-- A two-power tensor sum after an arbitrary binary port matrix. The
matrix need not be invertible, making this a slightly larger class than
the orbits used by CFGW. -/
def IsBinaryTwoPowerImage (f : Statement.Signature K 2) : Prop :=
  ∃ (T : Matrix (Fin 2) (Fin 2) K)
      (alpha beta coefficient : Fin 2 → K),
    f.table =
      (leftSignature T
        (binaryPowerSignature alpha beta coefficient f.arity)).table

/-- A coordinate-marked tensor after an invertible binary port matrix.
The distinguished unary carries any scalar multiple. -/
def IsBinaryCoordinateMarkedImage (f : Statement.Signature K 2) : Prop :=
  ∃ (T : Matrix (Fin 2) (Fin 2) K), IsUnit T.det ∧
    ∃ (base : Fin 2) (mark : Fin 2 → K),
      f.table =
        (leftSignature T
          (binaryMarkedSignature (binaryKronecker base) mark f.arity)).table

/-- The phase-linear factor occurs more than half as many times as
the arity. This polynomial condition is closed under scaling the
signature, including when the repeated unary occupies every port. -/
def InBinaryPhaseHighMultiplicity (phase : K)
    (f : Statement.Signature K 2) : Prop :=
  ∃ l : ℕ, f.arity < 2 * l ∧
    (Polynomial.C (1 : K) + Polynomial.C phase * Polynomial.X) ^ l ∣
      binarySignatureGeneratingPolynomial f

/-- High phase-linear multiplicity is preserved when every table
entry is multiplied by a scalar, including zero. -/
theorem InBinaryPhaseHighMultiplicity.scale
    (phase scalar : K) (f : Statement.Signature K 2)
    (h : InBinaryPhaseHighMultiplicity phase f) :
    InBinaryPhaseHighMultiplicity phase
      ⟨f.arity, fun x => scalar * f.table x⟩ := by
  classical
  obtain ⟨l, hlarge, hdiv⟩ := h
  refine ⟨l, hlarge, ?_⟩
  have hpoly :
      binarySignatureGeneratingPolynomial
          (⟨f.arity, fun x => scalar * f.table x⟩ : Statement.Signature K 2) =
        C scalar * binarySignatureGeneratingPolynomial f := by
    unfold binarySignatureGeneratingPolynomial
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_mul]
    ring
  rw [hpoly]
  exact dvd_mul_of_dvd_right hdiv _

/-- The concrete exceptional shapes used in the rank-two application
of the Boolean planar Holant theorem. The paper's implications from
its affine, product, matchgate and special families to these shapes
remain separate from this definition. -/
def IsBinaryExceptionalShape (phase : K) (f : Statement.Signature K 2) : Prop :=
  f.arity ≤ 2 ∨
    InBinaryPhaseHighMultiplicity phase f ∨
    InBinaryRecurrenceTwo phase f ∨
    IsBinaryTwoPowerImage f ∨
    IsBinaryCoordinateMarkedImage f

end SymPlGH.GHStatement
