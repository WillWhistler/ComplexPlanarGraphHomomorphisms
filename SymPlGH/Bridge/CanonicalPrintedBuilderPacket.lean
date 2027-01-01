module

public import SymPlGH.Bridge.CanonicalPrintedCompactBasis
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Source-paid encoded compact-builder input packet

One uniform standard-TM2 program prints the finite generator order,
the canonical raw bounded-feature coordinate order, and every
generator's printed action grid. The changing degree is unary. The
typed compact-builder input depends on that degree, so it is decoded
at a stated dependent-data boundary. The decoder checks every raw
feature row and erases only its validity proof; the emitted packet
round-trips exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {X A K : Type}
  [Fintype X] [DecidableEq X]
  [Fintype A] [BEq A] [LawfulBEq A]

/-- Physical packet fields: finite generator labels, binary exponent
rows, and fixed-field action grid tables. -/
abbrev RawBuilderInputPacket (A K : Type) :=
  List A × (List (List ℕ) × List (List (List K)))

/-- Explicit self-delimiting encoding of the complete raw packet. -/
def rawBuilderInputPacketEncoding
    (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (RawBuilderInputPacket A K) :=
  prodBitEncoding (listBitEncoding aEncoding)
    (prodBitEncoding
      (listBitEncoding (listBitEncoding natBitEncoding))
      (listBitEncoding
        (listBitEncoding (listBitEncoding fieldEncoding))))

/-- Uniform source-paid packet printer. Every changing output field
is produced by a structured standard-TM2 program. -/
noncomputable def canonicalPrintedBuilderInputPacketProgram
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K) :
    Program ℕ (RawBuilderInputPacket A P.K)
      unaryNatBitEncoding
      (rawBuilderInputPacketEncoding aEncoding P.bitEncoding) := by
  let U := unaryNatBitEncoding
  let labels := constant U
    (listBitEncoding aEncoding)
    (canonicalGeneratorOrder (A := A))
  let features := boundedFeatureCoordinateOrderProgram
    (C := X × X)
  let cells := fixedGeneratorActionTablesProgram P generators
    (canonicalMatrixCoordinates (X := X))
    (canonicalGeneratorOrder (A := A))
  exact labels.fanout (features.fanout cells)

/-- The builder packet program computes the input packet of the printed builder. -/
@[simp] theorem canonicalPrintedBuilderInputPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (n : ℕ) :
    (canonicalPrintedBuilderInputPacketProgram P aEncoding
      generators).run n =
      (canonicalGeneratorOrder (A := A),
        ((boundedFeatureCoordinateOrderProgram
          (C := X × X)).run n,
          (fixedGeneratorActionTablesProgram P generators
            (canonicalMatrixCoordinates (X := X))
            (canonicalGeneratorOrder (A := A))).run n)) := by
  simp [canonicalPrintedBuilderInputPacketProgram]

omit [Fintype A] [BEq A] [LawfulBEq A] in
/-- Exact size decomposition of the complete self-delimiting packet.
This makes the finite label, raw feature-order, and action-cell
contributions separately auditable. -/
theorem rawBuilderInputPacketEncoding_size
    (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K)
    (packet : RawBuilderInputPacket A K) :
    (rawBuilderInputPacketEncoding aEncoding fieldEncoding).size
        packet =
      2 * (listBitEncoding aEncoding).size packet.1 + 1 +
      (2 * (listBitEncoding (listBitEncoding natBitEncoding)).size
          packet.2.1 + 1 +
        (listBitEncoding
          (listBitEncoding (listBitEncoding fieldEncoding))).size
          packet.2.2) := by
  simp [rawBuilderInputPacketEncoding,
    prodBitEncoding_size]

omit [BEq A] [LawfulBEq A] in
/-- The entire encoded packet has a uniform polynomial bit bound in
the unary source degree. The witness includes the exact field-output
bit cost of every printed generator action cell. -/
theorem canonicalPrintedBuilderInputPacket_polynomialSize
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K) :
    ∃ constant exponent : ℕ,
      ∀ n : ℕ,
        (rawBuilderInputPacketEncoding aEncoding
          P.bitEncoding).size
            ((canonicalPrintedBuilderInputPacketProgram P aEncoding
              generators).run n) ≤
          constant * (unaryNatBitEncoding.size n + 1) ^ exponent :=
  (canonicalPrintedBuilderInputPacketProgram P aEncoding
    generators).outputSize

end SymPlGH.Bridge
