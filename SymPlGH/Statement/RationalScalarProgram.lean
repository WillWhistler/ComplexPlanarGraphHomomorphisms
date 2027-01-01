module

public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Complexity.Structured.FixedRationalCircuit
public import Mathlib.Tactic

/-!
# Rational scalars in a fixed field presentation

The rational inclusion into one fixed presented field is a fixed rational
linear coordinate map. Its constants are the chosen coordinates of one.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- The coordinates of a rational scalar are that scalar times the coordinates of 1. -/
theorem Presentation.coordinates_algebraMap_rat
    (value : ℚ) (index : Fin P.dimension) :
    P.coordinates ((algebraMap ℚ P.K) value) index =
      value * P.coordinates 1 index := by
  have h : (algebraMap ℚ P.K) value = value • (1 : P.K) := by
    simp [Algebra.smul_def]
  rw [h, map_smul]
  rfl

/-- One coordinate of a rational scalar after inclusion in `P.K`. -/
noncomputable def Presentation.rationalScalarCoordinateProgram
    (index : Fin P.dimension) :
    Program ℚ ℚ ratBitEncoding ratBitEncoding :=
  (rationalMultiplication.comp
    ((Program.identity ratBitEncoding).fanout
      (constant ratBitEncoding ratBitEncoding
        (P.coordinates 1 index)))).transport
    (fun value => P.coordinates ((algebraMap ℚ P.K) value) index)
    (by intro value; exact (P.coordinates_algebraMap_rat value index).symm)

/-- Running `P.rationalScalarCoordinateProgram` on `value` returns `P.coordinates ((algebraMap ℚ
    P.K) value) index`. -/
@[simp] theorem Presentation.rationalScalarCoordinateProgram_run
    (index : Fin P.dimension) (value : ℚ) :
    (P.rationalScalarCoordinateProgram index).run value =
      P.coordinates ((algebraMap ℚ P.K) value) index := rfl

/-- Polynomial-time rational inclusion under the fixed rational-coordinate
encoding of the target field. -/
noncomputable def Presentation.rationalScalarProgram :
    Program ℚ P.K ratBitEncoding P.bitEncoding := by
  let raw := vectorFixedRationalPrograms
    ratBitEncoding P.dimension P.rationalScalarCoordinateProgram
  exact {
    run := algebraMap ℚ P.K
    outputSize := PolynomialOutputSize.transport_encoding
      (id : ℚ → ℚ) (algebraMap ℚ P.K)
      (by intro value; rfl)
      (by
        intro value
        change (rationalVectorEncoding P.dimension).encode
            (raw.run value) =
          (rationalVectorEncoding P.dimension).encode
            (P.coordinates ((algebraMap ℚ P.K) value))
        congr 1)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      (id : ℚ → ℚ) (algebraMap ℚ P.K)
      (by intro value; rfl)
      (by
        intro value
        change (rationalVectorEncoding P.dimension).encode
            (raw.run value) =
          (rationalVectorEncoding P.dimension).encode
            (P.coordinates ((algebraMap ℚ P.K) value))
        congr 1)
      raw.polytime
  }

/-- Running `P.rationalScalarProgram` on `value` returns `(algebraMap ℚ P.K) value`. -/
@[simp] theorem Presentation.rationalScalarProgram_run (value : ℚ) :
    P.rationalScalarProgram.run value = (algebraMap ℚ P.K) value := rfl

end SymPlGH.Statement
