module

public import SymPlGH.Bridge.Compact.CompactCanonicalCapPolynomial
public import SymPlGH.Bridge.CanonicalPrintedBuilderPacket

/-!
# Concrete source packet paying for the compact witness cap

The source word is the unary degree paired with the costed
canonical builder packet. That packet literally includes generator
order, bounded-feature coordinate rows, and printed finite action
tables. The proved degree-polynomial witness cap is therefore bounded
by one fixed monomial in this complete encoded packet length.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity

/-- The source packet paying for the compact witness cap: a degree and a builder input. -/
abbrev CanonicalCompactCapSource (A K : Type) :=
  ℕ × RawBuilderInputPacket A K

/-- The bit encoding of `CanonicalCompactCapSource A K`. -/
noncomputable def canonicalCompactCapSourceEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (CanonicalCompactCapSource A K) :=
  prodBitEncoding unaryNatBitEncoding
    (rawBuilderInputPacketEncoding aEncoding fieldEncoding)

/-- The complete concrete source word for a fixed presented matrix
palette and a varying unary degree. Its packet fields are printed by
the standard-TM2 builder-packet program. -/
noncomputable def canonicalCompactCapSource
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (degree : ℕ) :
    CanonicalCompactCapSource A P.K :=
  (degree,
    (canonicalPrintedBuilderInputPacketProgram P aEncoding
      generators).run degree)

end SymPlGH.Bridge
