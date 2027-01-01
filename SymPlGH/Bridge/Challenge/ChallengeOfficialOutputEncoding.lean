module

public import SymPlGH.Bridge.Challenge.ChallengeRawCodeSerializer
public import SymPlGH.Bridge.Challenge.ChallengeRelabelMachine

/-!
# Official output words for certified planar code operations

The raw-backed planar subtype is useful for structured machines. The exact
serializer above converts its output to the original challenge encoding.
Thus the disjoint-union and edge-relabeling implementations can
return official planar-input words, with no representation assumption hidden
in a polynomial-time claim.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Reencode one certified planar input from reusable raw bytes to its
official three-bit statement word. -/
theorem planeInput_rawBackedToOfficial_polytime
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (planeInputRawBackedBitEncoding P)
      (planeInputBitEncoding P)
      (id : PlaneInput P → PlaneInput P) := by
  exact PolytimeComputable.transport_encoding
    (rawInputEncoding := rawCodeBitEncoding)
    (rawOutputEncoding :=
      bitizedEncoding encodeRawCode encodeRawCode_injective)
    (rawFunction := id)
    (inputMap := fun input : PlaneInput P => input.val)
    (function := id)
    (fun _ => rfl)
    (fun _ => rfl)
    rawCode_official_serializer_polytime

/-- Passing from the raw-backed encoding to the official encoding has polynomial output size. -/
theorem planeInput_rawBackedToOfficial_outputSize
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (planeInputRawBackedBitEncoding P)
      (planeInputBitEncoding P)
      (id : PlaneInput P → PlaneInput P) := by
  exact PolynomialOutputSize.transport_encoding
    (rawInputEncoding := rawCodeBitEncoding)
    (rawOutputEncoding :=
      bitizedEncoding encodeRawCode encodeRawCode_injective)
    (rawFunction := id)
    (inputMap := fun input : PlaneInput P => input.val)
    (function := id)
    (fun _ => rfl)
    (fun _ => rfl)
    rawCode_official_serializer_outputSize

/-- The identity on plane inputs, from the raw-backed encoding to the official one. -/
noncomputable def planeInputRawBackedToOfficialProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P) (PlaneInput P)
      (planeInputRawBackedBitEncoding P)
      (planeInputBitEncoding P) where
  run := id
  outputSize := planeInput_rawBackedToOfficial_outputSize P
  polytime := planeInput_rawBackedToOfficial_polytime P

end SymPlGH.Bridge
