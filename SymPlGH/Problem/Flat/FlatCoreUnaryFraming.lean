module

public import SymPlGH.Problem.Flat.FlatCorePaidLocalFrame
public import SymPlGH.Problem.Actual.ActualBinaryLabelInsertion
public import SymPlGH.Problem.Ordered.OrderedBoundaryBarePort
public import SymPlGH.Problem.Ordered.OrderedMixedBinary
public import SymPlGH.Problem.Binary.BinaryFiniteType
/-!
# Paid local framing from the one-port theorem

Public nonhardness controls the unary split frame. Normalized
effective shifts can therefore be chosen on both shores before
testing higher-arity rays or selecting a neutral return.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
  [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]
  (positive : 0 < q) (reduced : D.HasReducedCore)
  (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
  (balanced : D.UniformZerothMoments)
  (couponPositive : 0 < D.couponExponent) (periodic : ∀ i j, D.core i j ^ D.couponExponent = 1)
  (rowGram : ∀ i i' : Fin q,
    (∑ j, F.complexEmbedding (D.core i j) * star (F.complexEmbedding (D.core i' j))) =
      if i = i' then (q : ℂ) else 0)
  (columnGram : ∀ j j' : Fin q,
    (∑ i, F.complexEmbedding (D.core i j) * star (F.complexEmbedding (D.core i j'))) =
      if j = j' then (q : ℂ) else 0)

local notation "PublicBits" => SymPlGH.GHStatement.publicInputBits.toFinEncoding
local notation "PublicValue" => value D.originalPresentation.symmetricBlockPresentation
private abbrev ValueBits (E : ExactFieldPresentation) := valueBitEncoding E.toValueCodecPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
