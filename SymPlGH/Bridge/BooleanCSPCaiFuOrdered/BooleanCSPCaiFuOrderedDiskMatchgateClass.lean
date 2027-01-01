module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateToDisk
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateForcedPorts
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDichotomyEasyClass

/-!
# The ordered disk graph class of planar Boolean CSP

A graph realization uses the actual weighted perfect-matching sum
after the one-bit ports have been deleted. Extending the coefficient
field keeps the same edges, drawing, and cyclic boundary order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (HasBinaryMatchgateIdentities)
open scoped Classical BigOperators

noncomputable section

/-- An ordered graph matching signature with a disk drawing whose
boundary cut gives the displayed order of the external vertices. -/
def HasOrderedDiskMatchgateRealization {K : Type} [Field K]
    (signature : SymPlGH.Statement.Signature K 2) : Prop :=
  ∃ (inner edges : ℕ) (graph : OrderedOpenWeightedGraph K signature.arity inner edges),
    Nonempty graph.OrderedDiskDrawing ∧ ∀ word, signature.table word = graph.signature word

namespace OrderedOpenWeightedGraph

variable {K F : Type} [Field K] [Field F] {n m e : ℕ}
  (graph : OrderedOpenWeightedGraph K n m e) (map : K →+* F)

/-- Apply a coefficient embedding to every edge weight. -/
def mapWeights : OrderedOpenWeightedGraph F n m e where
  source := graph.source
  target := graph.target
  distinct := graph.distinct
  weight edge := map (graph.weight edge)

theorem mapWeights_signature (word : Fin n → Fin 2) :
    (graph.mapWeights map).signature word = map (graph.signature word) := by
  unfold OrderedOpenWeightedGraph.signature
  have choices : Finset.univ.filter ((graph.mapWeights map).IsPerfectMatching word) =
      Finset.univ.filter (graph.IsPerfectMatching word) := by
    ext selected
    simp only [Finset.mem_filter]
    rfl
  rw [choices, map_sum]
  apply Finset.sum_congr rfl
  intro selected _
  exact (map_prod map graph.weight selected).symm

def OrderedDiskDrawing.mapWeights (D : graph.OrderedDiskDrawing) :
    (graph.mapWeights map).OrderedDiskDrawing where
  disk := D.disk
  portCircle := D.portCircle
  portOrder := D.portOrder

end OrderedOpenWeightedGraph

theorem HasOrderedDiskMatchgateRealization.map {K F : Type} [Field K] [Field F]
    {signature : SymPlGH.Statement.Signature K 2}
    (realizes : HasOrderedDiskMatchgateRealization signature) (map : K →+* F) :
    HasOrderedDiskMatchgateRealization (signature.map map) := by
  obtain ⟨inner, edges, graph, ⟨drawing⟩, table⟩ := realizes
  refine ⟨inner, edges, graph.mapWeights map, ⟨drawing.mapWeights graph map⟩, ?_⟩
  intro word
  change Fin signature.arity → Fin 2 at word
  exact (congrArg map (table word)).trans (graph.mapWeights_signature map word).symm

/-- The actual disk graph matching sum obeys the ordered identities in
the same deletion convention. -/
theorem HasOrderedDiskMatchgateRealization.hasBinaryMatchgateIdentities
    {K : Type} [Field K] {signature : SymPlGH.Statement.Signature K 2}
    (realizes : HasOrderedDiskMatchgateRealization signature) :
    HasBinaryMatchgateIdentities signature := by
  obtain ⟨_, _, graph, ⟨drawing⟩, table⟩ := realizes
  have htable : signature =
      (⟨signature.arity, graph.signature⟩ : SymPlGH.Statement.Signature K 2) := by
    cases signature
    congr 1
    exact funext table
  rw [htable]
  exact graph.deletionSignature_hasBinaryMatchgateIdentities_of_retained
    (drawing.retainedBoundary_hasBinaryMatchgateIdentities graph)

/-- Each complex row in the full Hadamard basis is an actual ordered
weighted disk graph matching signature. -/
def FixedLanguageCaiFuH2MDiskGraphClass (P : Presentation 2)
    (language : WeightedLanguage P.K 2) : Prop :=
  ∀ label : Fin language.signatureCount, HasOrderedDiskMatchgateRealization
    ((⟨language.arity label, caiFuFullHadamard (language.signature label)⟩ :
      SymPlGH.Statement.Signature P.K 2).map (presentationComplexEmbedding P))

theorem fixedLanguageCaiFuH2MDiskGraphClass_to_identity (P : Presentation 2)
    (language : WeightedLanguage P.K 2) (graph : FixedLanguageCaiFuH2MDiskGraphClass P language) :
    FixedLanguageCaiFuH2MIdentityClass P language := by
  intro label
  exact (hasBinaryMatchgateIdentities_map_iff (presentationComplexEmbedding P) _).mp
    ((graph label).hasBinaryMatchgateIdentities)

end
end SymPlGH.Bridge
