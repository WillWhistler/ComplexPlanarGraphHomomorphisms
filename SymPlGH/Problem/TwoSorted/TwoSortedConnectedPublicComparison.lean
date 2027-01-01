module

public import SymPlGH.Problem.TwoSorted.TwoSortedBareHardness
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import SymPlGH.Reduction.StructuredFiniteQueryEvaluator
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall

/-! The public symmetric-block compiler can ask only for connected,
nonempty sorted graphs. -/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

/-- Shore exchange preserves the connected nonempty input promise. -/
theorem PlaneInput.connectedHostNonempty_swapShores (input : PlaneInput)
    (connected : ConnectedHostNonempty input) : ConnectedHostNonempty input.swapShores := by
  refine ⟨by simpa only [PlaneInput.swapShores, GraphCode.swapShores, Nat.add_comm] using connected.1, ?_⟩
  let g := input.val
  let h := Classical.choose input.property
  have ordinary : (g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).Preconnected := connected.2
  have numbered : (g.numberedGraph h).Preconnected :=
    ordinary.edgeEquiv g.edgeEquiv.symm
      (fun edge => by simpa only [Equiv.apply_symm_apply] using
        (g.toOrdinaryCode_src h (g.edgeEquiv.symm edge)).symm)
      (fun edge => by simpa only [Equiv.apply_symm_apply] using
        (g.toOrdinaryCode_dst h (g.edgeEquiv.symm edge)).symm)
  have original : (g.toGraph h).Preconnected := by
    simpa [GraphCode.numberedGraph, MultiGraph.relabel] using
      numbered.relabel finSumFinEquiv.symm (Equiv.refl _)
  have reversed : (g.toGraph h).reverse.Preconnected := by
    simpa only [MultiGraph.reverse, MultiGraph.reorient, ite_true] using
      original.reorient (fun _ => true)
  have swapped : (g.swapShores.toGraph (g.swapShores_valid h)).Preconnected := by
    rw [g.swapShores_graph h]
    exact reversed.relabel (Equiv.sumComm _ _) g.swapShoresEdgeEquiv
  have result := (swapped.relabel finSumFinEquiv (Equiv.refl _)).edgeEquiv g.swapShores.edgeEquiv
    (g.swapShores.toOrdinaryCode_src (g.swapShores_valid h))
    (g.swapShores.toOrdinaryCode_dst (g.swapShores_valid h))
  exact result

private theorem castSource_queries
    {A Q B D : Type} {Aenc : BitEncoding A} {Qenc : BitEncoding Q}
    {Benc : BitEncoding B} {Denc : BitEncoding D} {first last : A → B} {target : Q → D}
    (same : first = last)
    (query : StructuredFiniteQuery Aenc Qenc Benc Denc first target) (input : A) :
    (same ▸ query : StructuredFiniteQuery Aenc Qenc Benc Denc last target).queries input =
      query.queries input := by
  subst last
  rfl

private theorem connectedProper_queries {l r : ℕ} (P : Presentation l r)
    (input : ConnectedProperBipartiteInput) :
    (connectedProperBlockReverseFiniteQuery P).queries input =
      (connectedBlockReverseAllFiniteQuery P).queries (connectedProperBipartiteTypedProgram.run input) := by
  unfold connectedProperBlockReverseFiniteQuery
  dsimp only
  exact castSource_queries _ _ input

private theorem connectedTyped_queries {l r : ℕ} (P : Presentation l r)
    (input : ConnectedHostPlaneInput) :
    (connectedBlockReverseAllFiniteQuery P).queries input =
      if 0 < input.val.val.leftVertices + input.val.val.rightVertices then
        [input.val, input.val.swapShores] else [] := by
  change (connectedBlockReverseAllQueriesProgram P).run input = _
  rw [connectedBlockReverseAllQueriesProgram_run]
  split_ifs with h
  · have route := input.routedNonempty_of_pos h
    change (connectedBlockReverseFiniteQuery P).queries input.routedNonempty =
      [input.val, input.val.swapShores]
    change connectedBlockReverseQueriesProgram.run input.routedNonempty = _
    rw [connectedBlockReverseQueriesProgram_run, route]
  · rfl

/-- Every emitted block query is a connected, nonempty bipartite graph
with a declared orientation of its shores. -/
theorem publicBlockReverse_query_connected {l r : ℕ} (P : Presentation l r)
    (input : PlaneGraphInput) (query : PlaneInput)
    (member : query ∈ (publicBlockReverseFiniteQuery P).queries input) :
    ConnectedHostNonempty query := by
  rw [publicBlockReverseFiniteQuery_queries] at member
  obtain ⟨component, _, member⟩ := List.mem_flatMap.mp member
  change query ∈ (connectedPublicBlockQueriesProgram P).run component at member
  rw [connectedPublicBlockQueriesProgram_run] at member
  split_ifs at member
  · change query ∈ (connectedProperBlockReverseFiniteQuery P).queries
      (routeConnectedPublicGraphProgram.run component) at member
    rw [connectedProper_queries, connectedTyped_queries] at member
    split_ifs at member with nonempty
    · let typed := connectedProperBipartiteTypedProgram.run
        (routeConnectedPublicGraphProgram.run component)
      have host : ConnectedHostNonempty typed.val := ⟨nonempty, typed.property⟩
      have which : query = typed.val ∨ query = typed.val.swapShores := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using member
      rcases which with same | same
      · exact same.symm ▸ host
      · exact same.symm ▸ typed.val.connectedHostNonempty_swapShores host
    · exact (List.not_mem_nil member).elim
  · exact (List.not_mem_nil member).elim

abbrev ValueBits_twoSortedConnectedPublicComparison {l r : ℕ} (P : Presentation l r) :=
  SymPlGH.Bridge.valueBitEncoding P.field.toValueCodecPresentation

/-- The symmetric-block problem reduces to the connected nonempty sorted
problem. The connectedness certificates carry no encoded bits. -/
def publicBlockReverseConnectedFiniteQuery {l r : ℕ} (P : Presentation l r) :
    StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding
      connectedHostPublicBits (ValueBits_twoSortedConnectedPublicComparison P) (ValueBits_twoSortedConnectedPublicComparison P)
      (value P.symmetricBlockPresentation)
      (fun query : ConnectedHostNonemptyPlaneInput => bareValue P query.val) := by
  let original := publicBlockReverseFiniteQuery P
  have legal (input : PlaneGraphInput) :
      ∀ query ∈ original.queryProgram.run input, ConnectedHostNonempty query := by
    rw [original.queryProgram_run]
    exact publicBlockReverse_query_connected P input
  let program := (proofErasedForallListProgram ConnectedHostNonempty publicInputBits).comp
    (original.queryProgram.certifyOutput legal)
  have same (input : PlaneGraphInput) :
      (program.run input).map Subtype.val = original.queries input := by
    change (listSubtypeOfForall ConnectedHostNonempty
      (original.queryProgram.run input) (legal input)).map Subtype.val = original.queries input
    rw [listSubtypeOfForall_map_val, original.queryProgram_run]
  exact {
    queries := program.run
    recover := original.recover
    correct := by
      intro input
      change original.recover input
        ((program.run input).map (bareValue P ∘ Subtype.val)) = _
      have answers :
          (program.run input).map (bareValue P ∘ Subtype.val) =
            (original.queries input).map (bareValue P) := by
        rw [← List.map_map, same]
      exact (congrArg (original.recover input) answers).trans (original.correct input)
    queryProgram := program
    recoveryProgram := original.recoveryProgram
    queryProgram_run := by intro _; rfl
    recoveryProgram_run := original.recoveryProgram_run
  }

abbrev TwoSortedConnectedPublicComparison.FieldBits {l r : ℕ} (P : Presentation l r) :=
  (PlanarHom.Complexity.numberFieldEncoding P.field.planarHomBasis).toFinEncoding
open TwoSortedConnectedPublicComparison

/-- The block-to-connected-sorted reduction uses the same answer encoding. -/
def publicBlockToConnectedBareFieldFiniteQuery {l r : ℕ} (P : Presentation l r) :
    StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding
      connectedHostPublicBits (FieldBits P) (FieldBits P)
      (value P.symmetricBlockPresentation)
      (fun query : ConnectedHostNonemptyPlaneInput => bareValue P query.val) :=
  (publicBlockReverseConnectedFiniteQuery P).recodeValues
    (ghPublicAnswerReader P.field)
    (ghFieldAnswerToPublic P.field)
    (ghPublicAnswerReader_run P.field)
    (ghFieldAnswerToPublic_run P.field)

end SymPlGH.TwoSorted
