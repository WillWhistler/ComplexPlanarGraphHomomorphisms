module

public import SymPlGH.Bridge.Compact.CompactCanonicalCapPolynomial
public import SymPlGH.Bridge.Compact.CompactSuppliedRoundRawPrefixSize
public import SymPlGH.Bridge.Compact.CompactCanonicalCandidateThreadFoldSemantics
public import SymPlGH.Complexity.PolynomialGrowthAlgebra

/-!
# Actual compact-round thread cap is source-paid

The complete public round input is unary degree paired with the
prior raw accepted state. The exact thread cap depends on that raw
state length and on a fixed-presentation replay output polynomial of
the degree-polynomial transcript budget. It is therefore bounded by
one fixed monomial in the complete input word. Generator order and
the presented field remain fixed palette parameters.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity

/-- The bit encoding of `ℕ × RawCompactAcceptedState (List A) P.K`. -/
noncomputable def canonicalCompactRoundSourceEncoding
    {d : ℕ} (P : Presentation d)
    {A : Type} (aEncoding : BitEncoding A) :
    BitEncoding
      (ℕ × RawCompactAcceptedState (List A) P.K) :=
  prodBitEncoding unaryNatBitEncoding
    (rawCompactAcceptedStateEncoding
      (listBitEncoding aEncoding) P.bitEncoding)

end SymPlGH.Bridge
