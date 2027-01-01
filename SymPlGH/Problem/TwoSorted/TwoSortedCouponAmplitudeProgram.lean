module

public import SymPlGH.Problem.TwoSorted.TwoSortedCouponCountRecovery
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Statement.LagrangeSamplePolynomialProgram
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Bridge.Challenge.ChallengeFieldArithmetic

/-!
# Paid phase-coupon sample rows

Each count slot pays for one edge of the support. The fixed level cap
and count cap therefore pay for a complete unary sample budget. A
sample index sets the common periodic multiplier of each bundle width.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity
open SymPlGH.Complexity.Structured

private abbrev U := unaryNatBitEncoding
private abbrev N := natBitEncoding
private abbrev Values := listBitEncoding N
private abbrev ContextBits (bound : ℕ) := prodBitEncoding (couponCountBits bound) U
private abbrev SampleBits (bound : ℕ) := prodBitEncoding (ContextBits bound) N

private abbrev ValueBits (field : ExactFieldPresentation) :=
  valueBitEncoding field.toValueCodecPresentation

end SymPlGH.TwoSorted
