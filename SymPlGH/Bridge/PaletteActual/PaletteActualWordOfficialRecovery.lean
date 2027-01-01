module

public import SymPlGH.Bridge.PaletteActual.PaletteActualWordCircleFactor
public import SymPlGH.Bridge.PaletteActual.PaletteActualProjectiveWordRecovery
public import SymPlGH.Complexity.Structured.ProductRouting
public import Mathlib.Tactic

/-!
# Official actual-word query and exact scalar recovery

The source consists of a physical capped actual word, terminal palette
label bytes and their erased matching certificate, a unary circle
budget, and the exact projective scalar row. The query is compiled
from the physical word. The recovery multiplies the official oracle
answer by the computed circle factor and divides by the supplied
scalar product. Its exactness requires the scalar row to match the
physical trace and its product to be nonzero.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The scalar row remains part of the public augmented source; it is
not inferred from the physical word's signature tables. -/
abbrev ScalarLabelledActualWordSource
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :=
  CircleBoundedActualWordSource P signatureEncoding × List P.K

/-- The bit encoding of `ScalarLabelledActualWordSource P signatureEncoding`. -/
noncomputable def scalarLabelledActualWordSourceBitEncoding
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    BitEncoding (ScalarLabelledActualWordSource P signatureEncoding) :=
  prodBitEncoding
    (circleBoundedActualWordSourceBitEncoding P signatureEncoding)
    (listBitEncoding P.bitEncoding)

/-- The first projection compiles a single official planar query from
the actual word and its source-paid terminal palette labels. -/
noncomputable def scalarLabelledActualWordOfficialQueryProgram
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (ScalarLabelledActualWordSource P signatureEncoding)
      (PlaneInput P)
      (scalarLabelledActualWordSourceBitEncoding P signatureEncoding)
      (planeInputBitEncoding P) := by
  let C := circleBoundedActualWordSourceBitEncoding P signatureEncoding
  let L := listBitEncoding P.bitEncoding
  let A := labelledActualWordSourceBitEncoding P signatureEncoding
  let U := listBitEncoding unitBitEncoding
  let physical := ((projectFirst A U).restrictInput).comp
    (projectFirst C L)
  exact (labelledActualWordOfficialQueryProgram P signatureEncoding).comp
    physical

/-- The scalar labelled official query program writes the query and its scalar. -/
@[simp] theorem scalarLabelledActualWordOfficialQueryProgram_run
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : ScalarLabelledActualWordSource P signatureEncoding) :
    (scalarLabelledActualWordOfficialQueryProgram P
      signatureEncoding).run source =
      (labelledActualWordOfficialQueryProgram P
        signatureEncoding).run source.1.val.1 := rfl

/-- A single query and its exact loop factor are both computed from
the same source-paid actual word. -/
noncomputable def scalarLabelledActualWordQueryFactorProgram
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (ScalarLabelledActualWordSource P signatureEncoding)
      (PlaneInput P × P.K)
      (scalarLabelledActualWordSourceBitEncoding P signatureEncoding)
      (prodBitEncoding (planeInputBitEncoding P)
        (valueBitEncoding P)) := by
  let C := circleBoundedActualWordSourceBitEncoding P signatureEncoding
  let L := listBitEncoding P.bitEncoding
  exact (scalarLabelledActualWordOfficialQueryProgram P signatureEncoding).fanout
    ((circleBoundedActualWordFactorProgram P signatureEncoding).comp
      (projectFirst C L))

/-- The official answer multiplied by the printed factor is the
literal value of the computed closed actual diagram. -/
theorem scalarLabelledActualWordQueryFactor_value
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : ScalarLabelledActualWordSource P signatureEncoding) :
    let pair := (scalarLabelledActualWordQueryFactorProgram P
      signatureEncoding).run source
    pair.2 * holant P.palette pair.1.val =
      (actualWordClosedResult P signatureEncoding
        source.1.val.1.val.1).val.evaluate Fin.elim0 := by
  dsimp only
  rw [show (scalarLabelledActualWordQueryFactorProgram P
      signatureEncoding).run source =
      ((scalarLabelledActualWordOfficialQueryProgram P
        signatureEncoding).run source,
       (circleBoundedActualWordFactorProgram P
        signatureEncoding).run source.1) from rfl]
  rw [circleBoundedActualWordFactorProgram_run,
    scalarLabelledActualWordOfficialQueryProgram_run]
  exact (labelledActualWordOfficialQueryProgram_value P
    signatureEncoding source.1.val.1).symm

/-- Standard TM2 recovery from the augmented source and one exact
oracle answer. All field operations use the fixed presentation. -/
noncomputable def scalarLabelledActualWordRecoveryProgram
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (ScalarLabelledActualWordSource P signatureEncoding × P.K)
      P.K
      (prodBitEncoding
        (scalarLabelledActualWordSourceBitEncoding P signatureEncoding)
        (valueBitEncoding P))
      (valueBitEncoding P) := by
  let C := circleBoundedActualWordSourceBitEncoding P signatureEncoding
  let L := listBitEncoding P.bitEncoding
  let S := scalarLabelledActualWordSourceBitEncoding P signatureEncoding
  let V := valueBitEncoding P
  let augmented := projectFirst S V
  let circleSource := (projectFirst C L).comp augmented
  let factor := (circleBoundedActualWordFactorProgram P
    signatureEncoding).comp circleSource
  let answer := projectSecond S V
  let corrected := (bitizedFieldMultiplicationProgram P).comp
    (factor.fanout answer)
  let correctedCoordinates :=
    (presentation_value_encoding_adapters P).toCoordinatesProgram.comp corrected
  let scalars := (projectSecond C L).comp augmented
  let scalarProduct := P.fieldListProduct.comp scalars
  let quotient := P.divisionProgram.comp
    (correctedCoordinates.fanout scalarProduct)
  exact (presentation_value_encoding_adapters P).toStatementProgram.comp quotient

/-- The recovery program divides the answer by the circle and scalar factors. -/
@[simp] theorem scalarLabelledActualWordRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : ScalarLabelledActualWordSource P signatureEncoding)
    (answer : P.K) :
    (scalarLabelledActualWordRecoveryProgram P
      signatureEncoding).run (source, answer) =
        ((circleBoundedActualWordFactorProgram P
          signatureEncoding).run source.1 * answer) /
          source.2.prod := rfl

/-- Exact recovery from one official query under the explicit
physical-trace/scalar equation and nonzero projective scalar. -/
theorem scalarLabelledActualWordRecovery_exact
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : ScalarLabelledActualWordSource P signatureEncoding)
    (target : P.K)
    (hscalar : source.2.prod ≠ 0)
    (htrace :
      (actualWordClosedResult P signatureEncoding
        source.1.val.1.val.1).val.evaluate Fin.elim0 =
        source.2.prod * target) :
    (scalarLabelledActualWordRecoveryProgram P signatureEncoding).run
      (source, holant P.palette
        ((scalarLabelledActualWordOfficialQueryProgram P
          signatureEncoding).run source).val) = target := by
  rw [scalarLabelledActualWordRecoveryProgram_run]
  have hvalue := scalarLabelledActualWordQueryFactor_value P
    signatureEncoding source
  dsimp at hvalue
  rw [show (scalarLabelledActualWordQueryFactorProgram P
      signatureEncoding).run source =
      ((scalarLabelledActualWordOfficialQueryProgram P
        signatureEncoding).run source,
       (circleBoundedActualWordFactorProgram P
        signatureEncoding).run source.1) from rfl] at hvalue
  dsimp at hvalue
  rw [scalarLabelledActualWordOfficialQueryProgram_run]
  rw [hvalue, htrace]
  exact mul_div_cancel_left₀ target hscalar

end SymPlGH.Bridge
