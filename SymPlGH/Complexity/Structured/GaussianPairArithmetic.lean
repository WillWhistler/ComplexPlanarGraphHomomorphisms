module

public import SymPlGH.Complexity.Structured.IntegerAddition
public import Mathlib.Tactic.Ring

/-!
# Exact signed-pair arithmetic for fourth-root block factors

A pair of binary encoded integers represents `a+bι` for a supplied
element `ι` with `ι²=-1`. Addition and multiplication are standard
TM2 programs built from the checked signed-integer programs. This
gives a concrete output format for Gaussian block factors without
assuming a variable number-field presentation.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- A Gaussian integer `a + b i`, as a pair of integers. -/
abbrev GaussianPair := ℤ × ℤ

/-- The bit encoding of `GaussianPair`, as pairs of `intBitEncoding` and `intBitEncoding`. -/
abbrev gaussianPairEncoding : BitEncoding GaussianPair :=
  prodBitEncoding intBitEncoding intBitEncoding

/-- The value `a + b ι` of a pair in a ring with a chosen `ι`. -/
def gaussianPairValue
    {K : Type*} [CommRing K]
    (ι : K) (pair : GaussianPair) : K :=
  (pair.1 : K) + (pair.2 : K) * ι

/-- The sum of two Gaussian pairs. -/
def gaussianPairAdd
    (left right : GaussianPair) : GaussianPair :=
  (left.1 + right.1, left.2 + right.2)

/-- The product of two Gaussian pairs. -/
def gaussianPairMul
    (left right : GaussianPair) : GaussianPair :=
  (left.1 * right.1 - left.2 * right.2,
    left.1 * right.2 + left.2 * right.1)

/-- The value `a + bι` of a sum of Gaussian integer pairs is the sum of their values. -/
theorem gaussianPairValue_add
    {K : Type*} [CommRing K]
    (ι : K) (left right : GaussianPair) :
    gaussianPairValue ι (gaussianPairAdd left right) =
      gaussianPairValue ι left +
        gaussianPairValue ι right := by
  simp [gaussianPairValue, gaussianPairAdd]
  ring

/-- When `ι ^ 2 = -1`, the value of a product of Gaussian integer pairs is the product of their
    values. -/
theorem gaussianPairValue_mul
    {K : Type*} [CommRing K]
    (ι : K) (hι : ι ^ 2 = -1)
    (left right : GaussianPair) :
    gaussianPairValue ι (gaussianPairMul left right) =
      gaussianPairValue ι left *
        gaussianPairValue ι right := by
  simp [gaussianPairValue, gaussianPairMul]
  calc
    _ = ((left.1 : K) + (left.2 : K) * ι) *
          ((right.1 : K) + (right.2 : K) * ι) +
            ((left.2 : K) * (right.2 : K)) *
              (-1 - ι ^ 2) := by ring
    _ = _ := by rw [hι]; ring

/-- Two checked integer additions give one Gaussian-pair addition. -/
noncomputable def gaussianPairAdditionProgram :
    Program (GaussianPair × GaussianPair) GaussianPair
      (prodBitEncoding gaussianPairEncoding gaussianPairEncoding)
      gaussianPairEncoding := by
  let Z := intBitEncoding
  let G := gaussianPairEncoding
  let I := prodBitEncoding G G
  let left : Program (GaussianPair × GaussianPair)
      GaussianPair I G := projectFirst G G
  let right : Program (GaussianPair × GaussianPair)
      GaussianPair I G := projectSecond G G
  let a := (projectFirst Z Z).comp left
  let b := (projectSecond Z Z).comp left
  let c := (projectFirst Z Z).comp right
  let d := (projectSecond Z Z).comp right
  let real := integerAddition.comp (a.fanout c)
  let imag := integerAddition.comp (b.fanout d)
  exact (real.fanout imag).transport
    (fun input => gaussianPairAdd input.1 input.2)
    (by rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl)

/-- The program adds two Gaussian integer pairs. -/
@[simp] theorem gaussianPairAdditionProgram_run
    (left right : GaussianPair) :
    gaussianPairAdditionProgram.run (left, right) =
      gaussianPairAdd left right := rfl

/-- Four checked integer multiplications and two checked
add/subtract operations give one Gaussian-pair multiplication. -/
noncomputable def gaussianPairMultiplicationProgram :
    Program (GaussianPair × GaussianPair) GaussianPair
      (prodBitEncoding gaussianPairEncoding gaussianPairEncoding)
      gaussianPairEncoding := by
  let Z := intBitEncoding
  let G := gaussianPairEncoding
  let I := prodBitEncoding G G
  let left : Program (GaussianPair × GaussianPair)
      GaussianPair I G := projectFirst G G
  let right : Program (GaussianPair × GaussianPair)
      GaussianPair I G := projectSecond G G
  let a := (projectFirst Z Z).comp left
  let b := (projectSecond Z Z).comp left
  let c := (projectFirst Z Z).comp right
  let d := (projectSecond Z Z).comp right
  let ac := integerMultiplication.comp (a.fanout c)
  let bd := integerMultiplication.comp (b.fanout d)
  let ad := integerMultiplication.comp (a.fanout d)
  let bc := integerMultiplication.comp (b.fanout c)
  let real := integerSubtraction.comp (ac.fanout bd)
  let imag := integerAddition.comp (ad.fanout bc)
  exact (real.fanout imag).transport
    (fun input => gaussianPairMul input.1 input.2)
    (by rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl)

/-- The program multiplies two Gaussian integer pairs. -/
@[simp] theorem gaussianPairMultiplicationProgram_run
    (left right : GaussianPair) :
    gaussianPairMultiplicationProgram.run (left, right) =
      gaussianPairMul left right := rfl

end SymPlGH.Complexity.Structured
