module

public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Diagram.RawBoundaryRotateRecordProgram
public import SymPlGH.Diagram.RawBoundaryRotateSize

/-!
# Complete standard-machine endpoint for total raw boundary rotation

The fixed-field raw encoding is literally the framed-list encoding of its
serialization. The indexed list program computes the exact serialization of
the rotated record, so byte-preserving encoding transport gives the complete
standard polynomial-time TM2. This applies to every unchecked raw record.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The complete raw cyclic boundary shift is computed by a standard
polynomial-time two-tape machine under the canonical raw-record encoding. -/
theorem rotateBoundary_polytime :
    PolytimeComputable
      bitEncoding bitEncoding rotateBoundary := by
  exact PolytimeComputable.transport_encoding
    (inputMap := serialise)
    (function := rotateBoundary)
    (fun _ => rfl)
    (by
      intro code
      change
        (listBitEncoding
          (listBitEncoding natBitEncoding)).encode
            (rotateSerialisedProgram.run code.serialise) =
          bitEncoding.encode code.rotateBoundary
      rw [rotateSerialisedProgram_serialise]
      rfl)
    rotateSerialisedProgram.polytime

/-- Proof-carrying program for the total raw cyclic boundary shift. -/
noncomputable def rotateBoundaryProgram :
    Program RawShapeCode RawShapeCode
      bitEncoding bitEncoding where
  run := rotateBoundary
  outputSize := rotateBoundary_polynomialOutputSize
  polytime := rotateBoundary_polytime

end SymPlGH.Diagram.RawShapeCode
