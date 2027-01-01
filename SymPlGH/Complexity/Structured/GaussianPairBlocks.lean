module

public import SymPlGH.Complexity.Structured.GaussianPairArithmetic
public import SymPlGH.Complexity.Structured.BooleanPhaseTable
public import SymPlGH.Core.Boolean.BooleanQuadraticBlocks

/-!
# Exact fourth-root block factors as signed integer pairs

Each of the four unary phases and sixteen hyperbolic block factors
is a fixed Gaussian integer pair. Their finite lookup programs are
standard polynomial-time TM2s under the displayed two-integer output
encoding. Evaluation at any supplied root `ι²=-1` gives exactly the
phase-sensitive block formulas.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- The fourth root of unity `i^tag`, as a Gaussian pair. -/
def gaussianPhase4 (tag : Fin 4) : GaussianPair :=
  match tag.val with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

/-- The difference of two Gaussian pairs. -/
def gaussianPairSub
    (left right : GaussianPair) : GaussianPair :=
  (left.1 - right.1, left.2 - right.2)

/-- The value of a difference of Gaussian integer pairs is the difference of their values. -/
theorem gaussianPairValue_sub
    {K : Type*} [CommRing K]
    (ι : K) (left right : GaussianPair) :
    gaussianPairValue ι (gaussianPairSub left right) =
      gaussianPairValue ι left -
        gaussianPairValue ι right := by
  simp [gaussianPairValue, gaussianPairSub]
  ring

/-- When `ι ^ 2 = -1`, the Gaussian pair of a phase tag has value `ι ^ tag`. -/
theorem gaussianPhase4_value
    {K : Type*} [CommRing K]
    (ι : K) (hι : ι ^ 2 = -1)
    (tag : Fin 4) :
    gaussianPairValue ι (gaussianPhase4 tag) =
      fourthPhase ι (tag.val : ZMod 4) := by
  fin_cases tag
  · simp [gaussianPhase4, gaussianPairValue,
      fourthPhase]
  · simp [gaussianPhase4, gaussianPairValue,
      fourthPhase_one]
  · simpa [gaussianPhase4, gaussianPairValue]
      using (fourthPhase_two ι hι).symm
  · simpa [gaussianPhase4, gaussianPairValue]
      using (fourthPhase_three ι hι).symm

/-- The unary block factor `1 + i^tag`. -/
def gaussianUnaryBlock (tag : Fin 4) : GaussianPair :=
  gaussianPairAdd (1, 0) (gaussianPhase4 tag)

/-- The hyperbolic block factor of two tags. -/
def gaussianHyperbolicBlock
    (first second : Fin 4) : GaussianPair :=
  gaussianPairAdd
    (gaussianPairAdd (1, 0) (gaussianPhase4 second))
    (gaussianPairMul (gaussianPhase4 first)
      (gaussianPairSub (1, 0)
        (gaussianPhase4 second)))

/-- When `ι ^ 2 = -1`, the unary block pair for a tag has value `1 + ι ^ tag`. -/
theorem gaussianUnaryBlock_value
    {K : Type*} [CommRing K]
    (ι : K) (hι : ι ^ 2 = -1)
    (tag : Fin 4) :
    gaussianPairValue ι (gaussianUnaryBlock tag) =
      1 + fourthPhase ι (tag.val : ZMod 4) := by
  rw [gaussianUnaryBlock, gaussianPairValue_add,
    gaussianPhase4_value ι hι]
  simp [gaussianPairValue]

/-- When `ι ^ 2 = -1`, the hyperbolic block pair for two tags has the value of the corresponding
    hyperbolic block factor. -/
theorem gaussianHyperbolicBlock_value
    {K : Type*} [CommRing K]
    (ι : K) (hι : ι ^ 2 = -1)
    (first second : Fin 4) :
    gaussianPairValue ι
      (gaussianHyperbolicBlock first second) =
      booleanHyperbolicBlock ι
        (first.val : ZMod 4)
        (second.val : ZMod 4) := by
  rw [gaussianHyperbolicBlock,
    gaussianPairValue_add,
    gaussianPairValue_add,
    gaussianPairValue_mul ι hι,
    gaussianPairValue_sub,
    gaussianPhase4_value ι hι,
    gaussianPhase4_value ι hι,
    booleanHyperbolicBlock_eq]
  simp [gaussianPairValue]

/-- Fixed finite lookup for one unary factor. -/
noncomputable def gaussianUnaryBlockProgram :
    Program (Fin 4) GaussianPair
      phase4BitEncoding gaussianPairEncoding :=
  ofFiniteDomain phase4BitEncoding
    gaussianPairEncoding gaussianUnaryBlock

/-- Fixed finite lookup for one phase-sensitive hyperbolic factor. -/
noncomputable def gaussianHyperbolicBlockProgram :
    Program (Fin 4 × Fin 4) GaussianPair
      (prodBitEncoding phase4BitEncoding phase4BitEncoding)
      gaussianPairEncoding :=
  ofFiniteDomain
    (prodBitEncoding phase4BitEncoding phase4BitEncoding)
    gaussianPairEncoding
    (fun tags => gaussianHyperbolicBlock tags.1 tags.2)

/-- The program computes the unary block pair of a tag. -/
@[simp] theorem gaussianUnaryBlockProgram_run
    (tag : Fin 4) :
    gaussianUnaryBlockProgram.run tag =
      gaussianUnaryBlock tag := rfl

/-- The program computes the hyperbolic block pair of two tags. -/
@[simp] theorem gaussianHyperbolicBlockProgram_run
    (first second : Fin 4) :
    gaussianHyperbolicBlockProgram.run (first, second) =
      gaussianHyperbolicBlock first second := rfl

end SymPlGH.Complexity.Structured
