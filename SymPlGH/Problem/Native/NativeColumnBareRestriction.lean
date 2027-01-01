module

public import SymPlGH.Problem.Native.NativeColumnForwardInput
public import SymPlGH.Problem.Native.NativeColumnRestrictionValue
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedMixedEvaluator
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicAlgorithmIff
/-!
# Restriction of a bare block to one powered class

The neutral join makes any two-sorted source edgeful and connected,
including sources with isolated vertices. The added centres cost the
product of the two restricted shore sizes. The corner and rooted
probe programs then pay the individual column sector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.NativeColumnCoupon
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical Matrix

private abbrev fieldBits {q r : ℕ} (P : Presentation r q) :=
  (numberFieldEncoding P.field.planarHomBasis).toFinEncoding

end SymPlGH.TwoSorted
