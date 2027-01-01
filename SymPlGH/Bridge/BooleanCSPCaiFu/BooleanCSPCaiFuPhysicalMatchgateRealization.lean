module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedDiskMatchgateClass
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageDrawing
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinChordPfaffian
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageChordIdentity
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinCrossoverPlacement
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateScalarEdgeDrawing

/-!
# Actual ordered graph realizations of the matchgate identities

The signed passage graph realizes principal Pfaffians in the original
coefficient field. Trailing compulsory vertices account for singular
charts and either parity. A compulsory isolated edge then contributes
the chart's displayed scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.GHStatement (HasBinaryMatchgateIdentities)
open CaiGorenstein

/-- An actual ordered weighted graph realizes every principal
Pfaffian of the skew matrix by varying the retained boundary set. -/
theorem caiGorenstein_principalPfaffianGraph
    {K : Type} [Field K] [CharZero K] {n : ℕ} (matrix : Matrix (Fin n) (Fin n) K)
    (skew : ∀ i j, matrix j i = -matrix i j) :
    ∃ (inner edges : ℕ) (graph : OrderedOpenWeightedGraph K n inner edges),
      Nonempty graph.OrderedHalfPlaneDrawing ∧
      ∀ word, graph.signature word = pfaffianSet matrix (caiFuRetainedMatchgatePorts word) := by
  obtain ⟨boundary⟩ := parabolicBoundary_nonempty n
  refine ⟨passageInternalCount n, boundary.passageEdgeCount, boundary.numberedPassageGraph matrix,
    boundary.numberedPassageDrawing_nonempty_of_local matrix
      (fun neighborhoods site bound positive => exists_crossoverPlacement_small neighborhoods site bound positive), ?_⟩
  intro word
  exact (numberedPassageGraph_signature_eq_crossingSignedChordSum boundary matrix word).trans
    (pfaffianSet_eq_crossingSignedChordSum matrix skew (caiFuRetainedMatchgatePorts word)).symm

/-- The identities characterize actual ordered disk matchgates in the
same coefficient field, with the prescribed literal deletion bits. -/
theorem caiFuMatchgateIdentities_iff_orderedDiskMatchgate
    (P : Presentation 2) (signature : SymPlGH.Statement.Signature P.K 2) :
    HasBinaryMatchgateIdentities signature ↔ HasOrderedDiskMatchgateRealization signature := by
  let : CharZero P.K := algebraRat.charZero P.K
  constructor
  · intro identities
    obtain ⟨_, _, scalar, graph, drawing, value⟩ :=
      caiFuMatchgateIdentities_graph_of_principalRealization P signature identities
        (fun _ matrix skew => caiGorenstein_principalPfaffianGraph matrix skew)
    obtain ⟨inner, edges, exactGraph, ⟨exactDrawing⟩, exactValue⟩ :=
      graph.absorbScaledOrderedHalfPlaneGraph signature.table scalar drawing value
    exact ⟨inner, edges, exactGraph, ⟨exactDrawing.toDisk⟩, exactValue⟩
  · exact HasOrderedDiskMatchgateRealization.hasBinaryMatchgateIdentities

/-- The original-field chart evaluator applies on exactly the
complex ordered graph-matchgate branch in the full Hadamard basis. -/
theorem fixedLanguageCaiFuH2MDiskGraphClass_iff_chart
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    FixedLanguageCaiFuH2MDiskGraphClass P language ↔ FixedLanguageCaiFuH2MChartClass P language := by
  rw [← fixedLanguageCaiFuH2MIdentityClass_iff_chart]
  constructor
  · exact fixedLanguageCaiFuH2MDiskGraphClass_to_identity P language
  · intro identities label
    exact ((caiFuMatchgateIdentities_iff_orderedDiskMatchgate P _).mp (identities label)).map
      (presentationComplexEmbedding P)

end SymPlGH.Bridge
