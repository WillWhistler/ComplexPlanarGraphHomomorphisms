module

public import SymPlGH.Bridge.Compact.CompactCanonicalCapSourcePacket

/-!
# Physical construction of the complete canonical compact source

The source-capped candidate program uses a degree paired with the
printed builder packet. This program constructs that exact pair from
the unary degree, including the finite generator order, coordinate
order, and action cells. It is a standard-TM2 program because both
the identity copy and canonical packet printer are costed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The polynomial-time program sending `degree` to `canonicalCompactCapSource P aEncoding
    generators degree`. -/
noncomputable def canonicalCompactCapSourceProgram
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K) :
    Program ℕ (CanonicalCompactCapSource A P.K)
      unaryNatBitEncoding
      (canonicalCompactCapSourceEncoding aEncoding
        P.bitEncoding) :=
  (Program.identity unaryNatBitEncoding).fanout
    (canonicalPrintedBuilderInputPacketProgram P aEncoding
      generators)

/-- The cap source program computes the canonical cap source. -/
@[simp] theorem canonicalCompactCapSourceProgram_run
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (degree : ℕ) :
    (canonicalCompactCapSourceProgram P aEncoding
      generators).run degree =
      canonicalCompactCapSource P aEncoding generators degree := by
  rfl

end SymPlGH.Bridge
