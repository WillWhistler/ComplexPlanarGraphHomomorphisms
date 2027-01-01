module

public import SymPlGH.Problem.BlackFace.BlackFacePublicOccurrences

/-!
# A numbered face reads its tagged original occurrence addresses

A placed source may have inserted signed coupons and moved the
host occurrences to new darts. The origin row records one original
dart and payload at each selected physical address. The checked
program follows the actual face walk and looks up those tags.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

/-- The origin of a face occurrence: a number and a host word. -/
abbrev FaceOccurrenceOrigin := ℕ × FaceHostWord
/-- The bit encoding of `FaceOccurrenceOrigin`, as pairs of `natBitEncoding` and
    `bitstringEncoding`. -/
abbrev faceOccurrenceOriginBits : BitEncoding FaceOccurrenceOrigin :=
  prodBitEncoding natBitEncoding bitstringEncoding

private abbrev Origins := listBitEncoding faceOccurrenceOriginBits
private abbrev N := natBitEncoding

variable {K : Type} [Zero K] {d : ℕ}
variable (product : Signature K d 3) (trace : Signature K d 1) (product_word traceWord : FaceHostWord)

end SymPlGH.Record
