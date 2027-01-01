module

public import PlanarHom.ArithmeticCircuitPrimitives
public import PlanarHom.LocalProgramBridge
public import SymPlGH.Encoding.Integer

/-!
# Source integer words to local integer words

Both integer codecs use the constructor sign and the same binary natural
payload. The source escapes the sign as a product field; the local codec
writes it directly. The machine projects both fields and concatenates their
literal words.
-/

@[expose] public section

namespace PlanarHom.LocalIntegerRecode

open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.ArithmeticCircuitPrimitives
open SymPlGH

/-- A polynomial-time standard TM2 rewrites the source signed-integer word
to the local signed-integer word without changing its value. -/
theorem fp_recode :
    FP BitEncoding.int (BitEncoding.ofLocal intBitEncoding) id := by
  have parts := fp_int_parts
  have sign := parts.comp (fp_fst BitEncoding.bool BitEncoding.nat)
  have magnitude := parts.comp (fp_snd BitEncoding.bool BitEncoding.nat)
  have signBits : FP BitEncoding.int BitEncoding.bits
      (fun z => [((intParts z).1)]) :=
    sign.transportOutput (by intro _; rfl)
  have magnitudeBits : FP BitEncoding.int BitEncoding.bits
      (fun z => BitEncoding.nat.encode (intParts z).2) :=
    magnitude.transportOutput (by intro _; rfl)
  have joined : FP BitEncoding.int BitEncoding.bits
      (fun z => [((intParts z).1)] ++
        BitEncoding.nat.encode (intParts z).2) :=
    (signBits.pair magnitudeBits).comp fp_append
  exact joined.transportOutput (by
    intro z
    cases z <;> rfl)

end PlanarHom.LocalIntegerRecode
