module

public import SymPlGH.Bridge.Challenge.ChallengeClosedRawProgram
public import SymPlGH.Bridge.Challenge.ChallengeRawCodeEncoding
public import SymPlGH.Bridge.Challenge.ChallengeRawCodeScanner
public import SymPlGH.Bridge.Challenge.ChallengeRawCodeScannerRun
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine

/-!
# Official input encoding for the closed constructor

The complete closed constructor already has a standard polynomial-time
machine under the decodable Boolean `RawCode` encoding. The challenge uses
its own three-bit alphabet encoding for certified planar inputs. The
finite-state scanner and alphabet decoder provide the standard TM2
translation between those representations. This file composes them with
the constructor and proves the typed endpoint.
-/

@[expose] public section

namespace SymPlGH.Bridge.ClosedOfficialEncoding

open SymPlGH.Statement
open SymPlGH.Complexity

/-- Erasing the planarity and incidence certificate has polynomial output
length in the official bit representation. -/
theorem planeInput_rawCode_outputSize
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (planeInputBitEncoding P) rawCodeBitEncoding
      (fun input : PlaneInput P => input.val) := by
  refine ⟨3, 1, ?_⟩
  intro input
  have h := rawCodeBitEncoding_size_le_three_planeInputBitEncoding
    P input
  simpa only [pow_one] using
    (Nat.le_trans h (Nat.mul_le_mul_left 3
      (Nat.le_add_right _ 1)))

/-- A standard polynomial-time translation of the official input bytes to
the raw-code bytes suffices to construct the exact typed closed diagram in
its raw-backed encoding. -/
theorem closedLabelledPlaneInput_polytime_of_translation
    {d : ℕ} (P : Presentation d)
    (translate :
      PolytimeComputable
        (planeInputBitEncoding P) rawCodeBitEncoding
        (fun input : PlaneInput P => input.val)) :
    PolytimeComputable
      (planeInputBitEncoding P)
      closedLabelledRawBackedBitEncoding
      (closedLabelledPlaneInput P) := by
  have hcomposed :=
    PolytimeComputable.comp
      ClosedRawProgram.candidateWord_polytime
      translate
      (planeInput_rawCode_outputSize P)
  exact PolytimeComputable.transport_encoding
    (rawFunction := ClosedRawProgram.candidateWord ∘
      (fun input : PlaneInput P => input.val))
    (inputMap := id)
    (function := closedLabelledPlaneInput P)
    (fun _ => rfl)
    (fun input => by
      change ClosedRawProgram.candidateWord input.val =
        closedLabelledRawBackedBitEncoding.encode
          (closedLabelledPlaneInput P input)
      rw [ClosedRawProgram.candidateWord_eq_closedRawBackedLabelledWord
        input.val input.property.1.2.2.1 input.property.1.2.2.2]
      exact closedRawBackedLabelledWord_planeInput P input)
    hcomposed

/-- Decode the official three-bit blocks, then run the standard raw-code
scanner. The intermediate alphabet word is one third the input length. -/
theorem rawCode_bitized_translation_polytime :
    PolytimeComputable
      (bitizedEncoding encodeRawCode encodeRawCode_injective)
      rawCodeBitEncoding
      (id : RawCode → RawCode) := by
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      (bitizedEncoding encodeRawCode
        encodeRawCode_injective).encode
      rawCodeBitEncoding.encode
      (id : RawCode → RawCode))
  exact tm2Polytime_comp_of_output_length
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodeRawCode encodeRawCode_injective⟩
    ⟨RawCodeScannerMachine.rawCodeWitness⟩
    Polynomial.X
    (by
      intro code
      simp only [Function.id_def,
        bitizedEncoding_encode,
        encodeAlphabetWord_length,
        Polynomial.eval_X]
      omega)

/-- The certificate erasure itself has a concrete standard polynomial-time
TM2 under the exact input encoding used in the challenge statement. -/
theorem planeInput_rawCode_polytime
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (planeInputBitEncoding P) rawCodeBitEncoding
      (fun input : PlaneInput P => input.val) := by
  exact PolytimeComputable.transport_encoding
    (rawInputEncoding :=
      bitizedEncoding encodeRawCode encodeRawCode_injective)
    (rawFunction := id)
    (inputMap := fun input : PlaneInput P => input.val)
    (function := fun input : PlaneInput P => input.val)
    (fun _ => rfl)
    (fun _ => rfl)
    rawCode_bitized_translation_polytime

/-- The certified planar-input closed constructor has a standard TM2
polynomial-time implementation in its raw-backed output encoding. -/
theorem closedLabelledPlaneInput_polytime
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (planeInputBitEncoding P)
      closedLabelledRawBackedBitEncoding
      (closedLabelledPlaneInput P) :=
  closedLabelledPlaneInput_polytime_of_translation P
    (planeInput_rawCode_polytime P)

end SymPlGH.Bridge.ClosedOfficialEncoding
