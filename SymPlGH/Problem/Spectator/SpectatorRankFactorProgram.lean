module

public import SymPlGH.Problem.Spectator.SpectatorTaggedFactor
public import SymPlGH.Algorithm.Pfaffian.BooleanHomogeneousRankCorrect
public import SymPlGH.Statement.FieldNaturalCastProgram
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Complexity.Structured.GeometricPowerFromFrames
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Exact scalar recovery from the spectator rank rows

The rectangular edge form is padded with zero rows and columns for
the square Boolean eliminator. Physical vertex frames and the
matrix rows pay for the two powers of two in the output.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.Spectator

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Bridge SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured
open scoped Classical BigOperators

noncomputable section

private abbrev MarkerBits := listBitEncoding natBitEncoding

private abbrev ValueBits (F : ExactFieldPresentation) : BitEncoding F.K :=
  valueBitEncoding F.toValueCodecPresentation

end
end SymPlGH.TwoSorted.Spectator
