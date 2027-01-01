module

public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Statement.RawCodeEncoding

/-!
# Size comparison between planar-input bit representations

The challenge's official alphabet is encoded in fixed three-bit symbols for
the machine bridge. The reusable raw-code Boolean encoding has a comparable
length on every certified planar input. These are size facts; no TM2 machine
translating between the representations is constructed here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The raw code encoding of a plane input is at most three times its plane input encoding. -/
theorem rawCodeBitEncoding_size_le_three_planeInputBitEncoding
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    rawCodeBitEncoding.size input.val ≤
      3 * (planeInputBitEncoding P).size input := by
  have h := rawCodeBitEncoding_size_le_encodePlaneInput_length P input
  rw [planeInputBitEncoding, bitizedEncoding_size]
  omega

/-- The plane input encoding is at most three times the raw code encoding. -/
theorem planeInputBitEncoding_size_le_three_rawCodeBitEncoding
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    (planeInputBitEncoding P).size input ≤
      3 * rawCodeBitEncoding.size input.val := by
  have h := encodePlaneInput_length_le_rawCodeBitEncoding_size P input
  rw [planeInputBitEncoding, bitizedEncoding_size]
  omega

end SymPlGH.Bridge
