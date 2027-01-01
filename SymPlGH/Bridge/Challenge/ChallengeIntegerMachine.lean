module

public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine
public import SymPlGH.Bridge.Challenge.ChallengeArithmeticEncoding
public import SymPlGH.Complexity.Structured.IntegerArithmetic
public import SymPlGH.Complexity.TM2.Composition
public import Mathlib.Tactic

/-!
# Machine translation of signed integer words

The statement writes a sign bit followed by the absolute magnitude. The
integrated integer encoding writes a constructor bit followed by `negSucc`
payload bits. A finite symbol map and a one-step product framer expose the
statement word as a signed-magnitude pair. The proved magnitude arithmetic
then converts to and from the integrated integer code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2SymbolMap
open SymPlGH.Complexity.TM2IntegerTag

abbrev magnitudeEncoding :=
  prodBitEncoding boolBitEncoding natBitEncoding

/-- Boolean source word underlying the statement's sign-and-absolute-value
integer code. -/
def signedMagnitudeWord (value : ℤ) : List Bool :=
  (integerSignedMagnitude value).1 ::
    natBitEncoding.encode (integerSignedMagnitude value).2

/-- The bits of the encoded integer are its signed magnitude word. -/
@[simp] theorem encodeInt_map_bitOfAlphabet (value : ℤ) :
    (encodeInt value).map bitOfAlphabet =
      signedMagnitudeWord value := by
  cases value with
  | ofNat magnitude =>
      simp [encodeInt, signedMagnitudeWord,
        encodeNat, integerSignedMagnitude,
        tagPayloadToMagnitude, TM2IntegerTag.tagPayload,
        List.map_map, Function.comp_def]
  | negSucc predecessor =>
      simp [encodeInt, signedMagnitudeWord,
        encodeNat, integerSignedMagnitude,
        tagPayloadToMagnitude, TM2IntegerTag.tagPayload,
        List.map_map, Function.comp_def]

/-- The signed magnitude word, as machine bits, is the integer encoding. -/
@[simp] theorem signedMagnitudeWord_map_bit
    (value : ℤ) :
    (signedMagnitudeWord value).map Computability.Γ'.bit =
      encodeInt value := by
  cases value with
  | ofNat magnitude =>
      simp [encodeInt, signedMagnitudeWord,
        encodeNat, integerSignedMagnitude,
        tagPayloadToMagnitude, TM2IntegerTag.tagPayload]
  | negSucc predecessor =>
      simp [encodeInt, signedMagnitudeWord,
        encodeNat, integerSignedMagnitude,
        tagPayloadToMagnitude, TM2IntegerTag.tagPayload]

/-- The signed magnitude word has the length of the integer encoding. -/
@[simp] theorem signedMagnitudeWord_length (value : ℤ) :
    (signedMagnitudeWord value).length =
      (encodeInt value).length := by
  have h := congrArg List.length
    (signedMagnitudeWord_map_bit value)
  simpa only [List.length_map] using h

/-- The three-bit product prefix is exactly the framed signed-magnitude
encoding. -/
@[simp] theorem magnitudeEncoding_encode
    (value : ℤ) :
    magnitudeEncoding.encode
        (integerSignedMagnitude value) =
      false :: (integerSignedMagnitude value).1 ::
        true :: natBitEncoding.encode
          (integerSignedMagnitude value).2 := by
  simp [magnitudeEncoding, prodBitEncoding_encode,
    productFirstFrame, boolBitEncoding_encode]

/-- One standard TM2 step frames the statement's raw sign and magnitude
as the integrated Boolean product. -/
noncomputable def signedMagnitudeFrameWitness :
    Turing.TM2ComputableInPolyTime
      signedMagnitudeWord magnitudeEncoding.encode
      integerSignedMagnitude where
  tm := toProductMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    simpa [signedMagnitudeWord] using
      toProductRun (integerSignedMagnitude value).1
        (natBitEncoding.encode
          (integerSignedMagnitude value).2)

/-- The product frame costs exactly two more bits than the raw sign and
magnitude word. -/
theorem magnitudeEncoding_length_eq
    (value : ℤ) :
    (magnitudeEncoding.encode
      (integerSignedMagnitude value)).length =
        (signedMagnitudeWord value).length + 2 := by
  rw [magnitudeEncoding_encode]
  simp [signedMagnitudeWord]

/-- The signed-magnitude circuit's TM2, viewed as a recoding of
the same integer rather than as a change of semantic type. -/
noncomputable def canonicalIntegerToMagnitudeFrameWitness :
    Turing.TM2ComputableInPolyTime
      intBitEncoding.encode
      (fun value : ℤ => magnitudeEncoding.encode
        (integerSignedMagnitude value))
      (id : ℤ → ℤ) := by
  let witness := Classical.choice
    integerSignedMagnitudeProgram.polytime
  exact
    { tm := witness.tm
      inputAlphabet := witness.inputAlphabet
      outputAlphabet := witness.outputAlphabet
      time := witness.time
      outputsFun := by
        intro value
        simpa only [id_eq,
          integerSignedMagnitudeProgram_run] using
          witness.outputsFun value }

/-- Removing the product frame from a signed-magnitude encoding retains
the same integer. -/
noncomputable def magnitudeFrameToRawIntegerWitness :
    Turing.TM2ComputableInPolyTime
      (fun value : ℤ => magnitudeEncoding.encode
        (integerSignedMagnitude value))
      signedMagnitudeWord
      (id : ℤ → ℤ) where
  tm := fromProductMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    simpa [signedMagnitudeWord,
      magnitudeEncoding_encode] using
      fromProductRun (integerSignedMagnitude value).1
        (natBitEncoding.encode
          (integerSignedMagnitude value).2)

/-- A decodable Boolean signed-magnitude representation of integers. It
uses the raw bits underlying the statement's alphabet word. -/
noncomputable def signedMagnitudeBitEncoding : BitEncoding ℤ where
  encode := signedMagnitudeWord
  decode bits :=
    match bits with
    | [] => none
    | sign :: magnitudeBits =>
        (natBitEncoding.decode magnitudeBits).map
          (fun magnitude =>
            integerOfSignedMagnitude (sign, magnitude))
  decode_encode value := by
    change
      ((natBitEncoding.decode
        (natBitEncoding.encode
          (integerSignedMagnitude value).2)).map
          (fun magnitude =>
            integerOfSignedMagnitude
              ((integerSignedMagnitude value).1,
                magnitude))) = some value
    rw [natBitEncoding.decode_encode]
    have hmag :
        (integerSignedMagnitude value).2 =
          value.natAbs := by
      cases value <;> rfl
    simpa only [Option.map_some,
      ← hmag, Prod.mk.eta] using
      congrArg some
        (integerOfSignedMagnitude_signedMagnitude value)

/-- The first magnitude framing step followed by the signed
magnitude arithmetic converts raw statement bits to the canonical integer
code. -/
theorem signed_magnitude_to_canonical_polytime :
    PolytimeComputable
      signedMagnitudeBitEncoding intBitEncoding
      (id : ℤ → ℤ) := by
  have bound (value : ℤ) :
      (magnitudeEncoding.encode
        (integerSignedMagnitude value)).length ≤
          (Polynomial.X + Polynomial.C 2).eval
            (signedMagnitudeWord value).length := by
    rw [magnitudeEncoding_length_eq]
    simp
  have result :=
    tm2Polytime_comp_of_output_length
      ⟨signedMagnitudeFrameWitness⟩
      integerOfSignedMagnitudeProgram.polytime
      (Polynomial.X + Polynomial.C 2) bound
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      signedMagnitudeWord intBitEncoding.encode
      (fun value : ℤ => value))
  simpa [Function.comp_def,
    integerOfSignedMagnitudeProgram_run,
    integerOfSignedMagnitude_signedMagnitude] using result

/-- The canonical integer circuit and one unframing step recover the raw
signed-magnitude bits. -/
theorem canonical_to_signed_magnitude_polytime :
    PolytimeComputable
      intBitEncoding signedMagnitudeBitEncoding
      (id : ℤ → ℤ) := by
  obtain ⟨bound, hbound⟩ :=
    integerSignedMagnitudeProgram.outputSize.exists_polynomial_majorant
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      intBitEncoding.encode signedMagnitudeWord
      (fun value : ℤ => value))
  simpa only [Function.comp_def, id_eq] using
    (tm2Polytime_comp_of_output_length
      ⟨canonicalIntegerToMagnitudeFrameWitness⟩
      ⟨magnitudeFrameToRawIntegerWitness⟩
      bound hbound)

/-- The identity on integers, from the signed-magnitude encoding to the canonical one. -/
noncomputable def signedMagnitudeToCanonicalProgram :
    Program ℤ ℤ
      signedMagnitudeBitEncoding intBitEncoding where
  run := id
  outputSize := by
    refine ⟨1, 1, ?_⟩
    intro value
    have h :=
      intBitEncoding_size_le_encodeInt_length value
    rw [← signedMagnitudeWord_length] at h
    simp only [id_eq, pow_one, one_mul]
    change intBitEncoding.size value ≤
      (signedMagnitudeWord value).length + 1
    omega
  polytime := signed_magnitude_to_canonical_polytime

/-- The identity on integers, from the canonical encoding to the signed-magnitude one. -/
noncomputable def canonicalToSignedMagnitudeProgram :
    Program ℤ ℤ
      intBitEncoding signedMagnitudeBitEncoding where
  run := id
  outputSize := by
    refine ⟨1, 1, ?_⟩
    intro value
    have h :=
      encodeInt_length_le_intBitEncoding_size_add_one value
    rw [← signedMagnitudeWord_length] at h
    simp only [id_eq, pow_one, one_mul]
    change (signedMagnitudeWord value).length ≤
      intBitEncoding.size value + 1
    exact h
  polytime := canonical_to_signed_magnitude_polytime

end SymPlGH.Bridge
