module

public import SymPlGH.Statement.RationalScalarProgram
public import SymPlGH.Complexity.Structured.IntegerToRational
public import SymPlGH.Complexity.Structured.GaussianPairBlockProduct

/-!
# Decoding signed Gaussian pairs in a fixed presented number field

A Gaussian output pair `(a,b)` is physically encoded as two signed
binary integers. The fixed presentation supplies exact rational
coordinates for field values. We first map each integer through the
canonical rational encoding into that field, then compute `a+b·ι`
using the checked field arithmetic circuits. The root `ι` may itself
be a physically supplied field input or a fixed constant of the
presentation-specific program. The relation `ι²=-1` is needed for
block-value semantics, not for this decoding operation.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Core

variable {d : ℕ} (P : Presentation d)

/-- Integer inclusion via the exact signed-integer to rational bridge
and the fixed presentation's rational-coordinate scalar program. -/
noncomputable def Presentation.integerScalarProgram :
    Program ℤ P.K intBitEncoding P.bitEncoding :=
  P.rationalScalarProgram.comp integerToRational

/-- Running `P.integerScalarProgram` on `value` returns `(value : P.K)`. -/
@[simp] theorem Presentation.integerScalarProgram_run
    (value : ℤ) :
    P.integerScalarProgram.run value = (value : P.K) := by
  simp [Presentation.integerScalarProgram]

/-- A source-paid root and a signed binary pair are decoded into one
canonically encoded field element. -/
noncomputable def Presentation.gaussianPairDecodeWithRootProgram :
    Program (P.K × GaussianPair) P.K
      (prodBitEncoding P.bitEncoding gaussianPairEncoding)
      P.bitEncoding := by
  let K := P.bitEncoding
  let G := gaussianPairEncoding
  let I := prodBitEncoding K G
  let root : Program _ _ I K := projectFirst K G
  let pair : Program _ _ I G := projectSecond K G
  let first : Program _ _ I intBitEncoding :=
    (projectFirst intBitEncoding intBitEncoding).comp pair
  let second : Program _ _ I intBitEncoding :=
    (projectSecond intBitEncoding intBitEncoding).comp pair
  let real : Program _ _ I K :=
    P.integerScalarProgram.comp first
  let imaginary : Program _ _ I K :=
    P.integerScalarProgram.comp second
  let weighted : Program _ _ I K :=
    P.multiplicationProgram.comp
      (imaginary.fanout root)
  exact (P.additionProgram.comp
    (real.fanout weighted)).transport
      (fun input => gaussianPairValue input.1 input.2)
      (by rintro ⟨ι, a, b⟩
          simp [gaussianPairValue,
            real, imaginary, weighted,
            first, second, root, pair])

/-- Running `P.gaussianPairDecodeWithRootProgram` on `(ι, pair)` returns `gaussianPairValue ι
    pair`. -/
@[simp] theorem Presentation.gaussianPairDecodeWithRootProgram_run
    (ι : P.K) (pair : GaussianPair) :
    P.gaussianPairDecodeWithRootProgram.run
      (ι, pair) = gaussianPairValue ι pair := rfl

/-- When the fourth root is fixed with the presentation, the binary
pair alone is the input. -/
noncomputable def Presentation.gaussianPairDecodeProgram
    (ι : P.K) :
    Program GaussianPair P.K
      gaussianPairEncoding P.bitEncoding :=
  (P.gaussianPairDecodeWithRootProgram.comp
    ((constant gaussianPairEncoding P.bitEncoding ι).fanout
      (Program.identity gaussianPairEncoding))).transport
        (gaussianPairValue ι)
        (fun _ => rfl)

/-- Running `P.gaussianPairDecodeProgram` on `pair` returns `gaussianPairValue ι pair`. -/
@[simp] theorem Presentation.gaussianPairDecodeProgram_run
    (ι : P.K) (pair : GaussianPair) :
    (P.gaussianPairDecodeProgram ι).run pair =
      gaussianPairValue ι pair := rfl

/-- Compose the exact finite block producer with the fixed-field
decoder. The input remains the two physically framed lists of unary
and hyperbolic phase tags. -/
noncomputable def Presentation.gaussianBlockDecodeProgram
    (ι : P.K) :
    Program
      (List (Fin 4) × List (Fin 4 × Fin 4))
      P.K gaussianBlockInputEncoding P.bitEncoding :=
  ((P.gaussianPairDecodeProgram ι).comp
    gaussianBlockProductProgram).transport
      (fun input => gaussianPairValue ι
        (gaussianBlockProduct input.1 input.2))
      (fun _ => rfl)

/-- Running `P.gaussianBlockDecodeProgram` on `(unary, pairs)` returns `gaussianPairValue ι
    (gaussianBlockProduct unary pairs)`. -/
@[simp] theorem Presentation.gaussianBlockDecodeProgram_run
    (ι : P.K) (unary : List (Fin 4))
    (pairs : List (Fin 4 × Fin 4)) :
    (P.gaussianBlockDecodeProgram ι).run
      (unary, pairs) =
        gaussianPairValue ι
          (gaussianBlockProduct unary pairs) := rfl

end SymPlGH.Statement
