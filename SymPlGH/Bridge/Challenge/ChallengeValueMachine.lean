module

public import SymPlGH.Bridge.Challenge.ChallengeRationalListMachine
public import SymPlGH.Bridge.Challenge.ChallengeFieldArithmetic
public import Mathlib.Tactic

/-!
# Complete fixed-field value translation

The statement encodes each presented-field value as a bracketed list of
rational coordinates. The rational-list translators and the exact finite-Pi
encoding equality give both standard TM2 directions. Fixed three-bit
alphabet adapters then supply the two Boolean representation witnesses
required by `ValueEncodingAdapters`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The raw statement value word translates to canonical rational-coordinate
bits in polynomial time for every fixed presentation. -/
theorem statement_value_to_coordinates_polytime
    {d : ℕ} (P : Presentation d) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodeValue P) P.bitEncoding.encode
        (id : P.K → P.K)) := by
  obtain ⟨witness⟩ :=
    statement_rational_list_to_canonical_polytime
  refine ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun := ?_
  }⟩
  intro value
  have hvector := rationalVector_encode_eq_list
    P.dimension (P.coordinates value)
  simpa only [encodeValue,
    P.bitEncoding_encode, hvector,
    id_eq] using
      witness.outputsFun
        (List.ofFn (P.coordinates value))

/-- Canonical rational-coordinate bits translate to the raw statement
value word in polynomial time. -/
theorem coordinates_to_statement_value_polytime
    {d : ℕ} (P : Presentation d) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        P.bitEncoding.encode (encodeValue P)
        (id : P.K → P.K)) := by
  obtain ⟨witness⟩ :=
    canonical_rational_list_to_statement_polytime
  refine ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun := ?_
  }⟩
  intro value
  have hvector := rationalVector_encode_eq_list
    P.dimension (P.coordinates value)
  simpa only [encodeValue,
    P.bitEncoding_encode, hvector,
    id_eq] using
      witness.outputsFun
        (List.ofFn (P.coordinates value))

/-- The challenge's three-bit value word translates to the exact
coordinate bit encoding in polynomial time. -/
theorem bitized_value_to_coordinates_polytime
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (valueBitEncoding P) P.bitEncoding
      (id : P.K → P.K) := by
  have hbound (value : P.K) :
      (encodeValue P value).length ≤
        Polynomial.X.eval
          ((valueBitEncoding P).encode value).length := by
    simp [valueBitEncoding, bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      (bitizedEncoding (encodeValue P)
        (encodeValue_injective P)).encode
      P.bitEncoding.encode
      (fun value : P.K => value))
  simpa only [Function.comp_def, id_eq] using
    (tm2Polytime_comp_of_output_length
      ⟨AlphabetDecodeMachine.unbitizeInputWitness
        (encodeValue P) (encodeValue_injective P)⟩
      (statement_value_to_coordinates_polytime P)
      Polynomial.X hbound)

/-- Exact coordinate bits translate to the challenge's three-bit value
word in polynomial time. -/
theorem coordinates_to_bitized_value_polytime
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      P.bitEncoding (valueBitEncoding P)
      (id : P.K → P.K) := by
  have hbound (value : P.K) :
      (encodeValue P value).length ≤
        (Polynomial.C 4 * Polynomial.X).eval
          (P.bitEncoding.encode value).length := by
    have h :=
      encodeValue_length_le_four_coordinateRatBitEncoding_size
        P value
    rw [coordinateRatBitEncoding_eq_bitEncoding] at h
    simpa [BitEncoding.size] using h
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      P.bitEncoding.encode
      (bitizedEncoding (encodeValue P)
        (encodeValue_injective P)).encode
      (fun value : P.K => value))
  simpa only [Function.comp_def, id_eq] using
    (tm2Polytime_comp_of_output_length
      (coordinates_to_statement_value_polytime P)
      ⟨AlphabetMachine.bitizeOutputWitness
        (encodeValue P) (encodeValue_injective P)⟩
      (Polynomial.C 4 * Polynomial.X) hbound)

/-- The two value-translation machines, for every fixed presentation.
This closes the encoding premise of all six transferred field arithmetic
programs. -/
theorem presentation_value_encoding_adapters
    {d : ℕ} (P : Presentation d) :
    ValueEncodingAdapters P where
  toCoordinates := bitized_value_to_coordinates_polytime P
  toStatement := coordinates_to_bitized_value_polytime P

/-- All field arithmetic endpoints hold unconditionally under the
challenge's bitized value encoding. -/
noncomputable def bitizedFieldAdditionProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  (presentation_value_encoding_adapters P).additionProgram

/-- The polynomial-time program sending `value` to `-value`. -/
noncomputable def bitizedFieldNegationProgram
    {d : ℕ} (P : Presentation d) :
    Program P.K P.K
      (valueBitEncoding P) (valueBitEncoding P) :=
  (presentation_value_encoding_adapters P).negationProgram

/-- The polynomial-time program sending `(left, right)` to `left - right`. -/
noncomputable def bitizedFieldSubtractionProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  (presentation_value_encoding_adapters P).subtractionProgram

/-- The polynomial-time program sending `(left, right)` to `left * right`. -/
noncomputable def bitizedFieldMultiplicationProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  (presentation_value_encoding_adapters P).multiplicationProgram

/-- The polynomial-time program sending `value` to `value⁻¹`. -/
noncomputable def bitizedFieldInverseProgram
    {d : ℕ} (P : Presentation d) :
    Program P.K P.K
      (valueBitEncoding P) (valueBitEncoding P) :=
  (presentation_value_encoding_adapters P).inverseProgram

/-- The polynomial-time program sending `(left, right)` to `left / right`. -/
noncomputable def bitizedFieldDivisionProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  (presentation_value_encoding_adapters P).divisionProgram

/-- The addition program adds field elements. -/
@[simp] theorem bitizedFieldAdditionProgram_run
    {d : ℕ} (P : Presentation d) (left right : P.K) :
    (bitizedFieldAdditionProgram P).run (left, right) =
      left + right :=
  rfl

/-- The negation program negates field elements. -/
@[simp] theorem bitizedFieldNegationProgram_run
    {d : ℕ} (P : Presentation d) (value : P.K) :
    (bitizedFieldNegationProgram P).run value = -value :=
  rfl

/-- The subtraction program subtracts field elements. -/
@[simp] theorem bitizedFieldSubtractionProgram_run
    {d : ℕ} (P : Presentation d) (left right : P.K) :
    (bitizedFieldSubtractionProgram P).run (left, right) =
      left - right :=
  rfl

/-- The bitized multiplication program computes the product of two field elements. -/
@[simp] theorem bitizedFieldMultiplicationProgram_run
    {d : ℕ} (P : Presentation d) (left right : P.K) :
    (bitizedFieldMultiplicationProgram P).run (left, right) =
      left * right :=
  rfl

/-- The inverse program inverts field elements. -/
@[simp] theorem bitizedFieldInverseProgram_run
    {d : ℕ} (P : Presentation d) (value : P.K) :
    (bitizedFieldInverseProgram P).run value = value⁻¹ :=
  rfl

/-- The bitized division program computes the quotient of two field elements. -/
@[simp] theorem bitizedFieldDivisionProgram_run
    {d : ℕ} (P : Presentation d) (left right : P.K) :
    (bitizedFieldDivisionProgram P).run (left, right) =
      left / right :=
  rfl

end SymPlGH.Bridge
