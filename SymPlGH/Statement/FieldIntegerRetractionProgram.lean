module

public import SymPlGH.Statement.RationalScalarRetractionProgram
public import SymPlGH.Complexity.Structured.RationalNaturalCast
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Reading integer-valued coefficients from a fixed presented field

The rational coordinate retraction is exact on the rational subfield.
Reading the canonical rational numerator therefore recovers any
integer-valued field element. Outside that image the machine is total
but no integer-recovery claim is made.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- Fixed-field value to signed numerator of its rational coordinate.
This is a standard-TM2 program through the supplied presentation. -/
noncomputable def Presentation.fieldIntegerRetractionProgram :
    Program P.K ℤ P.bitEncoding intBitEncoding :=
  ((projectFirst intBitEncoding natBitEncoding).comp
    rationalPartsProgram).comp P.rationalRetractionProgram

/-- Running `P.fieldIntegerRetractionProgram` on `value` returns `(P.rationalRetractionProgram.run
    value).num`. -/
@[simp] theorem Presentation.fieldIntegerRetractionProgram_run
    (value : P.K) :
    P.fieldIntegerRetractionProgram.run value =
      (P.rationalRetractionProgram.run value).num := by
  simp [Presentation.fieldIntegerRetractionProgram]

/-- The extraction is exact for every signed integer embedded in the
presented field, including negative coefficients. -/
theorem Presentation.fieldIntegerRetractionProgram_integer
    (value : ℤ) :
    P.fieldIntegerRetractionProgram.run
      ((algebraMap ℚ P.K) (value : ℚ)) = value := by
  rw [P.fieldIntegerRetractionProgram_run,
    P.rationalRetractionProgram_algebraMap]
  simp

/-- Apply the exact signed extraction to every physically framed
coefficient of a field-valued answer row. -/
noncomputable def Presentation.fieldIntegerRowRetractionProgram :
    Program (List P.K) (List ℤ)
      (listBitEncoding P.bitEncoding)
      (listBitEncoding intBitEncoding) :=
  mapFramedList P.fieldIntegerRetractionProgram

/-- Running `P.fieldIntegerRowRetractionProgram` on `values` returns `values.map
    P.fieldIntegerRetractionProgram.run`. -/
@[simp] theorem Presentation.fieldIntegerRowRetractionProgram_run
    (values : List P.K) :
    P.fieldIntegerRowRetractionProgram.run values =
      values.map P.fieldIntegerRetractionProgram.run := by
  rfl

end SymPlGH.Statement
