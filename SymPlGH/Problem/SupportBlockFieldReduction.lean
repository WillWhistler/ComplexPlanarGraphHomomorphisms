module

public import SymPlGH.Problem.SupportBlockAllReduction
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Fixed-field support-block reduction and hardness transport

The public rooted restriction uses the challenge's coordinate words.
Adaptive substitution uses the fixed binary number-field word. The two
proved value converters make the all-input reduction compatible with
the guarded adaptive compiler.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact

/-- The support-block finite-query reduction with fixed-basis binary
answers on both sides. -/
def supportBlockAllFieldFiniteQuery {q : ℕ} (P : Presentation q)
    (c : (PlanarHom.RootedRestriction.colorSupport
      P.interaction.table P.interaction.symmetric).ConnectedComponent) :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value (P.restrictToFinset (supportBlockFinset P c)))
      (value P) :=
  (supportBlockAllFiniteQuery P c).recodeValues
    (ghPublicAnswerReader P.field)
    (ghFieldAnswerToPublic P.field)
    (ghPublicAnswerReader_run P.field)
    (ghFieldAnswerToPublic_run P.field)

/-- Hardness of one actual numerical support block transfers to the
whole symmetric planar GH matrix. The compiler replaces each adaptive
child query by the costed nonadaptive component and orbit-pin batch. -/
theorem supportBlock_isTuringHard {q : ℕ} (P : Presentation q)
    (c : (PlanarHom.RootedRestriction.colorSupport
      P.interaction.table P.interaction.symmetric).ConnectedComponent)
    (hard : IsTuringHard
      (P.restrictToFinset (supportBlockFinset P c))) :
    IsTuringHard P := by
  let Q := P.restrictToFinset (supportBlockFinset P c)
  apply (isTuringHard_iff_structuredGHAdaptive P).mpr
  intro problem
  obtain ⟨outer⟩ :=
    ((isTuringHard_iff_structuredGHAdaptive Q).mp hard) problem
  exact ⟨outer.compOfOracleOutputSize
    (supportBlockAllFieldFiniteQuery P c) []
    (ghFieldValue_polynomialOutputSize P)⟩

end SymPlGH.GHStatement
