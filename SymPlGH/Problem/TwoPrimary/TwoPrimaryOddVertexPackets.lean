module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOddPacketWriter
public import SymPlGH.Problem.FourthDifferenceGraphVertexPackets
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Select and place a unary packet for the discarded factor
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Medial
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open scoped Classical

private abbrev N := natBitEncoding
private abbrev U := unaryNatBitEncoding
private abbrev Context := prodBitEncoding U U
private abbrev WordBits (labels : ℕ) := listBitEncoding (finBitEncoding labels)
private abbrev SiteBits (labels : ℕ) := prodBitEncoding N (prodBitEncoding U (WordBits labels))

variable {A : Type} [AddCommGroup A] (C : FixedAffineProductPresentation A)

end SymPlGH.TwoSorted.TwoPrimaryMarkLift
