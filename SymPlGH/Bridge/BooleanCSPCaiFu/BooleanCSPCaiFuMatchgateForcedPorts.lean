module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateHalfPlane
public import SymPlGH.Problem.Binary.BinaryMatchgateIdentityParity
public import PlanarHom.IncidenceEmbedding

/-!
# Keeping auxiliary ports in a graph matchgate

A bordered chart is a principal Pfaffian with one block of trailing
modes always retained. In a graph realization those vertices can be
relabelled internal. A simultaneous Boolean complement reconciles
the occupied chart convention with the deletion convention.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.Gaussian SymPlGH.Algorithm.Pfaffian
open PlanarHom.MultiGraph
open SymPlGH.GHStatement (HasBinaryMatchgateIdentities binaryXor binaryXorShiftSignature binaryXor_right_self)

noncomputable section

namespace OrderedOpenWeightedGraph

def forceTrailingVertexEquiv (n r m : ℕ) :
    Fin n ⊕ Fin (r + m) ≃ Fin (n + r) ⊕ Fin m :=
  ((Equiv.sumCongr (Equiv.refl (Fin n)) finSumFinEquiv.symm).trans
    (Equiv.sumAssoc (Fin n) (Fin r) (Fin m)).symm).trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin m)))

@[simp] theorem forceTrailingVertexEquiv_left {n r m : ℕ} (port : Fin n) :
    forceTrailingVertexEquiv n r m (.inl port) = .inl (Fin.castAdd r port) := by
  simp [forceTrailingVertexEquiv, finSumFinEquiv_apply_left]

@[simp] theorem forceTrailingVertexEquiv_aux {n r m : ℕ} (aux : Fin r) :
    forceTrailingVertexEquiv n r m (.inr (Fin.castAdd m aux)) = .inl (Fin.natAdd n aux) := by
  simp [forceTrailingVertexEquiv, ← finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

@[simp] theorem forceTrailingVertexEquiv_internal {n r m : ℕ} (internal : Fin m) :
    forceTrailingVertexEquiv n r m (.inr (Fin.natAdd r internal)) = .inr internal := by
  simp [forceTrailingVertexEquiv, ← finSumFinEquiv_apply_right]

variable {K : Type} {n r m e : ℕ} (graph : OrderedOpenWeightedGraph K (n + r) m e)

/-- Keep the trailing external vertices in every matching by
regarding them as internal, preserving the first `n` ports. -/
def forceTrailingPorts : OrderedOpenWeightedGraph K n (r + m) e where
  source row := (forceTrailingVertexEquiv n r m).symm (graph.source row)
  target row := (forceTrailingVertexEquiv n r m).symm (graph.target row)
  distinct row := fun equal => graph.distinct row ((forceTrailingVertexEquiv n r m).symm.injective equal)
  weight := graph.weight

/-- The deletion assignment leaves every newly internal port
present in the old graph. -/
def forceTrailingWord (word : Fin n → Fin 2) : Fin (n + r) → Fin 2 :=
  Fin.addCases word (fun _ => 0)

private theorem forceTrailingPorts_active [Field K] (word : Fin n → Fin 2)
    (v : Fin n ⊕ Fin (r + m)) :
    graph.forceTrailingPorts.active word v ↔
      graph.active (forceTrailingWord (r := r) word) (forceTrailingVertexEquiv n r m v) := by
  cases v with
  | inl port => simp [OrderedOpenWeightedGraph.active, forceTrailingWord]
  | inr inner =>
      cases inner using Fin.addCases with
      | left aux => simp [OrderedOpenWeightedGraph.active, forceTrailingWord]
      | right internal => simp [OrderedOpenWeightedGraph.active]

/-- Moving the trailing ports to the internal list leaves the
weighted matching sum unchanged at their retained assignment. -/
theorem forceTrailingPorts_signature [Field K] (word : Fin n → Fin 2) :
    graph.forceTrailingPorts.signature word =
      graph.signature (forceTrailingWord (r := r) word) := by
  classical
  let reindex := forceTrailingVertexEquiv n r m
  let full := forceTrailingWord (r := r) word
  have atOld (v : Fin (n + r) ⊕ Fin m) :
      graph.forceTrailingPorts.active word (reindex.symm v) ↔ graph.active full v := by
    simpa only [reindex, Equiv.apply_symm_apply] using graph.forceTrailingPorts_active word (reindex.symm v)
  have incident (selected : Finset (Fin e)) (v : Fin (n + r) ⊕ Fin m) :
      (selected.filter (fun row => graph.forceTrailingPorts.source row = reindex.symm v ∨
        graph.forceTrailingPorts.target row = reindex.symm v)) =
      selected.filter (fun row => graph.source row = v ∨ graph.target row = v) := by
    ext row
    simp [forceTrailingPorts, reindex]
  have perfect (selected : Finset (Fin e)) :
      graph.forceTrailingPorts.IsPerfectMatching word selected ↔ graph.IsPerfectMatching full selected := by
    constructor
    · intro yes
      refine ⟨?_, ?_⟩
      · intro row member
        exact ⟨(atOld _).mp (yes.1 row member).1, (atOld _).mp (yes.1 row member).2⟩
      · intro v active
        rw [← incident selected v]
        exact yes.2 (reindex.symm v) ((atOld v).mpr active)
    · intro yes
      refine ⟨?_, ?_⟩
      · intro row member
        exact ⟨(atOld _).mpr (yes.1 row member).1, (atOld _).mpr (yes.1 row member).2⟩
      · intro v active
        obtain ⟨old, rfl⟩ := reindex.symm.surjective v
        rw [incident]
        exact yes.2 old ((atOld old).mp active)
  have matchings : Finset.univ.filter (graph.forceTrailingPorts.IsPerfectMatching word) =
      Finset.univ.filter (graph.IsPerfectMatching full) := by
    ext selected
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact perfect selected
  unfold OrderedOpenWeightedGraph.signature
  rw [matchings]
  rfl

/-- The surviving named terminals keep their increasing order in
exactly the same plane drawing after relabelling the vertices. -/
def OrderedHalfPlaneDrawing.forceTrailingPorts (D : graph.OrderedHalfPlaneDrawing) :
    graph.forceTrailingPorts.OrderedHalfPlaneDrawing where
  drawing := D.drawing.pullback {
    vertex := (forceTrailingVertexEquiv n r m).toEmbedding
    edge := Function.Embedding.refl _
    src_eq := fun row => ((forceTrailingVertexEquiv n r m).apply_symm_apply (graph.source row)).symm
    dst_eq := fun row => ((forceTrailingVertexEquiv n r m).apply_symm_apply (graph.target row)).symm }
  portOnAxis port := by
    change (D.drawing.point (forceTrailingVertexEquiv n r m (.inl port))).2 = 0
    rw [forceTrailingVertexEquiv_left]
    exact D.portOnAxis _
  portOrder := by
    intro first second ordered
    change (D.drawing.point (forceTrailingVertexEquiv n r m (.inl first))).1 <
      (D.drawing.point (forceTrailingVertexEquiv n r m (.inl second))).1
    rw [forceTrailingVertexEquiv_left, forceTrailingVertexEquiv_left]
    exact D.portOrder ((Fin.strictMono_castAdd r) ordered)
  vertexUpper vertex := D.vertexUpper (forceTrailingVertexEquiv n r m vertex)
  curveUpper row time := D.curveUpper row time

end OrderedOpenWeightedGraph

/-- A zero boundary bit retains its vertex in the graph-matching
convention. -/
def caiFuRetainedMatchgatePorts {n : ℕ} (word : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter (fun port => word port = 0)

private theorem caiFuRetainedMatchgatePorts_trailing {n r : ℕ} (word : Fin n → Fin 2) :
    caiFuRetainedMatchgatePorts (OrderedOpenWeightedGraph.forceTrailingWord (r := r) word) =
      borderedPrincipalSupport r (occupiedBooleanPorts (binaryXor word (fun _ => 1))) := by
  ext port
  simp only [caiFuRetainedMatchgatePorts, Finset.mem_filter, Finset.mem_univ, true_and]
  cases port using Fin.addCases with
  | left port =>
      simp only [OrderedOpenWeightedGraph.forceTrailingWord, Fin.addCases_left,
        borderedPrincipalSupport_mem_physical, occupiedBooleanPorts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (show ∀ b : Fin 2, b = 0 ↔ b + 1 = 1 by decide) (word port)
  | right aux =>
      simp only [OrderedOpenWeightedGraph.forceTrailingWord, Fin.addCases_right,
        borderedPrincipalSupport_mem_auxiliary]

/-- To realize all ordered matchgate-identity tables, it suffices to
realize all principal Pfaffians of a full skew matrix in increasing
boundary order. Trailing auxiliary ports handle arbitrary parity and
singular coefficients without an inverse or a vacuum premise. -/
theorem caiFuMatchgateIdentities_graph_of_principalRealization
    (P : Presentation 2) (signature : SymPlGH.Statement.Signature P.K 2)
    (identities : HasBinaryMatchgateIdentities signature)
    (realize : ∀ (order : ℕ) (matrix : Matrix (Fin order) (Fin order) P.K),
      (∀ i j, matrix j i = -matrix i j) →
      ∃ (inner edges : ℕ) (graph : OrderedOpenWeightedGraph P.K order inner edges),
        Nonempty graph.OrderedHalfPlaneDrawing ∧
        ∀ word, graph.signature word = pfaffianSet matrix (caiFuRetainedMatchgatePorts word)) :
    ∃ (inner edges : ℕ) (scale : P.K) (graph : OrderedOpenWeightedGraph P.K signature.arity inner edges),
      Nonempty graph.OrderedHalfPlaneDrawing ∧ ∀ word, signature.table word = scale * graph.signature word := by
  let shift := binaryXorShiftSignature signature (fun _ => 1)
  have shifted : HasBinaryMatchgateIdentities shift := identities.xorShift signature (fun _ => 1)
  obtain ⟨chart⟩ := (caiFuMatchgateChart_iff_hasBinaryMatchgateIdentities P shift).mpr shifted
  obtain ⟨inner, edges, graph, ⟨drawing⟩, read⟩ :=
    realize (signature.arity + chart.auxiliaryCount)
      (borderedQuadratic chart.quadratic chart.linear) (borderedQuadratic_skew chart.quadratic chart.linear chart.skew)
  refine ⟨chart.auxiliaryCount + inner, edges, chart.scalar, graph.forceTrailingPorts,
    ⟨drawing.forceTrailingPorts⟩, fun word => ?_⟩
  rw [graph.forceTrailingPorts_signature, read, caiFuRetainedMatchgatePorts_trailing]
  have entry := chart.coefficients (binaryXor word (fun _ => 1))
  rw [borderedGaussianCoefficient_eq_liftedPfaffian] at entry
  change signature.table (binaryXor (binaryXor word (fun _ => 1)) (fun _ => 1)) = _ at entry
  rw [binaryXor_right_self] at entry
  exact entry

end

end SymPlGH.Bridge
