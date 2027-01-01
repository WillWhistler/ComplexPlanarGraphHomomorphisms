module

public import SymPlGH.Problem.ClosedBoundaryPairValue
public import PlanarHom.GraphComponentSemantics
public import PlanarHom.PlanarityLRFaceComponents

/-!
# Component products for occurrence-labelled multigraphs

Each occurrence receives its own numeric label before the checked
component extraction. Its original matrix is read from that label
in the output, including loops and parallel occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.GraphComponentCode
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E]

/-- Number both vertices and occurrences. The label of each occurrence
is its original position, independently of its endpoints. -/
def occurrenceCode (G : MultiGraph V E) : MixedCode where
  vertices := Fintype.card V
  edges := List.ofFn fun i : Fin (Fintype.card E) =>
    let e := (Fintype.equivFin E).symm i
    ⟨(Fintype.equivFin V (G.src e)).val, (Fintype.equivFin V (G.dst e)).val, i.val⟩
  unaries := []

/-- The occurrence code of a labelled multigraph is valid. -/
theorem occurrenceCode_valid (G : MultiGraph V E) :
    (occurrenceCode G).Valid (Fintype.card E) 0 := by
  constructor
  · intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact ⟨Fin.isLt _, Fin.isLt _, i.isLt⟩
  · intro u hu
    exact (List.not_mem_nil hu).elim

/-- The incidence equivalence of a multigraph with its occurrence code. -/
def occurrenceCodeIncidence (G : MultiGraph V E) :
    IncidenceEquiv G ((occurrenceCode G).toMultiGraph (occurrenceCode_valid G)) where
  vertex := Fintype.equivFin V
  edge := (Fintype.equivFin E).trans (finCongr (by simp [occurrenceCode]))
  src_eq e := by
    apply Fin.ext
    simp [MixedCode.toMultiGraph, occurrenceCode]
    exact congrArg (fun x => (Fintype.equivFin V (G.src x)).val)
      ((Fintype.equivFin E).symm_apply_apply e)
  dst_eq e := by
    apply Fin.ext
    simp [MixedCode.toMultiGraph, occurrenceCode]
    exact congrArg (fun x => (Fintype.equivFin V (G.dst x)).val)
      ((Fintype.equivFin E).symm_apply_apply e)

/-- The occurrence code of a labelled plane multigraph is planar valid. -/
theorem occurrenceCode_planarValid (G : MultiGraph V E) (plane : G.Planar) :
    (occurrenceCode G).PlanarValid (Fintype.card E) 0 :=
  ((occurrenceCode G).planarValid_iff (occurrenceCode_valid G)).mpr
    ((occurrenceCodeIncidence G).planar_iff.mp plane)

/-- Read the checked binary-label index carried by one occurrence. -/
def mixedOccurrenceLabel {b : ℕ} (g : MixedCode) (valid : g.Valid b 0)
    (i : Fin g.edges.length) : Fin b :=
  ⟨(g.edges.get i).2.2, (valid.1 _ (List.get_mem _ _)).2.2⟩

/-- The total evaluation of a mixed code is the labelled plane graph value with occurrence labels. -/
theorem mixedTotalValue_eq_occurrenceValue {C K : Type} [Fintype C] [CommSemiring K]
    {b : ℕ} (g : MixedCode) (valid : g.Valid b 0)
    (M : Fin b → Matrix C C K) :
    g.totalEvaluation M (Fin.elim0 : Fin 0 → C → K) (fun _ => 1) =
      labelledPlaneGraphValue (g.toMultiGraph valid) (fun i => M (mixedOccurrenceLabel g valid i)) := by
  rw [MixedCode.totalEvaluation_valid _ _ _ _ valid]
  have noUnary : g.unaries = [] := List.eq_nil_iff_forall_not_mem.mpr
    (fun u hu => Nat.not_lt_zero _ (valid.2 u hu).2)
  unfold MixedCode.evaluate labelledPlaneGraphValue GHStatement.labelledMultigraphValue
  apply Finset.sum_congr (Finset.ext (fun _ => by simp))
  intro σ _
  simp only [noUnary, List.map_nil, List.prod_nil, mul_one, Finset.prod_const_one, one_mul]
  rw [← Fin.prod_univ_fun_getElem g.edges (MixedCode.binaryValue g.vertices b M σ)]
  apply Finset.prod_congr rfl
  intro i _
  change MixedCode.binaryValue g.vertices b M σ (g.edges.get i) = _
  rw [MixedCode.binaryValue, dite_eq_left (valid.1 _ (List.get_mem _ i))]
  rfl

/-- A numbering preserving endpoints and edge tables preserves the
labelled value. -/
theorem labelledPlaneGraphValue_incidenceEquiv {V' E' C K : Type} [Fintype V'] [Fintype E']
    [Fintype C] [CommSemiring K]
    (G : MultiGraph V E) (H : MultiGraph V' E') (index : IncidenceEquiv G H)
    (W : E → Matrix C C K) (W' : E' → Matrix C C K) (tables : ∀ e, W' (index.edge e) = W e) :
    labelledPlaneGraphValue G W = labelledPlaneGraphValue H W' := by
  unfold labelledPlaneGraphValue GHStatement.labelledMultigraphValue
  apply Fintype.sum_equiv (Equiv.arrowCongr index.vertex (Equiv.refl C))
  intro σ
  apply Fintype.prod_equiv index.edge
  intro e
  change W e (σ (G.src e)) (σ (G.dst e)) =
    W' (index.edge e) ((Equiv.arrowCongr index.vertex (Equiv.refl C) σ) (H.src (index.edge e)))
      ((Equiv.arrowCongr index.vertex (Equiv.refl C) σ) (H.dst (index.edge e)))
  rw [tables, index.src_eq, index.dst_eq]
  simp [Equiv.arrowCongr, Function.comp_def]

/-- The occurrence label of an edge is its own index. -/
theorem occurrenceCode_label (G : MultiGraph V E) (e : E) :
    mixedOccurrenceLabel (occurrenceCode G) (occurrenceCode_valid G)
      ((occurrenceCodeIncidence G).edge e) = Fintype.equivFin E e := by
  apply Fin.ext
  simp [mixedOccurrenceLabel, occurrenceCodeIncidence, occurrenceCode]
  rfl

/-- Components are indexed by their positions in the literal component list. -/
abbrev OccurrenceComponentIndex (G : MultiGraph V E) :=
  Fin (components (occurrenceCode G)).length

/-- The occurrence code of a component. -/
def occurrenceComponentCode (G : MultiGraph V E) (j : OccurrenceComponentIndex G) : MixedCode :=
  (components (occurrenceCode G)).get j

/-- The occurrence component code is valid. -/
theorem occurrenceComponentCode_valid (G : MultiGraph V E) (j : OccurrenceComponentIndex G) :
    (occurrenceComponentCode G j).Valid (Fintype.card E) 0 :=
  components_valid (occurrenceCode G) (occurrenceCode_valid G) _ (List.get_mem _ j)

/-- The occurrence component code is connected. -/
theorem occurrenceComponentCode_connected (G : MultiGraph V E) (j : OccurrenceComponentIndex G) :
    (support (occurrenceComponentCode G j)).Connected :=
  components_connected (occurrenceCode G) (occurrenceCode_valid G) _ (List.get_mem _ j)

open PlanarHom.PlanarityLRDirect PlanarHom.PlanarityDepthFirstSearch

private theorem componentRoot_eq_of_support_connected {bt ut : ℕ}
    (g : MixedCode) (valid : g.Valid bt ut) (connected : (support g).Connected)
    (x y : Fin g.vertices) : componentRoot g x.val = componentRoot g y.val := by
  have preserved {u v : ℕ} (path : Reach g.edges u v) :
      componentRoot g u = componentRoot g v := by
    induction path with
    | refl => rfl
    | @tail _ _ _ next previous =>
      obtain ⟨_, e, he, direction⟩ := next
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      have ends : componentRoot g (g.edges.get i).1 = componentRoot g (g.edges.get i).2.1 := by
        simpa [PlanarityLRRawConstraints.edge, List.getD_eq_getElem?_getD] using
          PlanarityLRRealization.endpoints_componentRoot g valid i.isLt
      rcases direction with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact previous.trans (by simpa only [hs, ht] using ends)
      · exact previous.trans (by simpa only [hs, ht] using ends.symm)
  exact preserved ((support_reachable_iff g valid x y).mp (connected.preconnected x y))

/-- A connected support has a single DFS root, and every vertex is
assigned to that root by the computed DFS. -/
theorem exists_unique_dfsRoot_of_support_connected {bt ut : ℕ}
    (g : MixedCode) (valid : g.Valid bt ut) (connected : (support g).Connected) :
    ∃! root : Fin g.vertices,
      height g root.val = 0 ∧ ∀ v : Fin g.vertices, componentRoot g v.val = root.val := by
  let v : Fin g.vertices := Classical.choice connected.nonempty
  let root : Fin g.vertices := ⟨componentRoot g v.val, (componentRoot_spec g v.isLt).1⟩
  refine ⟨root, ⟨(componentRoot_spec g v.isLt).2.2, fun x => ?_⟩, ?_⟩
  · exact componentRoot_eq_of_support_connected g valid connected x v
  · intro r hr
    exact Fin.ext (hr.2 v).symm

/-- The multigraph of a component. -/
def occurrenceComponent (G : MultiGraph V E) (j : OccurrenceComponentIndex G) :
    MultiGraph (Fin (occurrenceComponentCode G j).vertices) (Fin (occurrenceComponentCode G j).edges.length) :=
  (occurrenceComponentCode G j).toMultiGraph (occurrenceComponentCode_valid G j)

/-- The occurrence component is planar. -/
theorem occurrenceComponent_planar (G : MultiGraph V E) (plane : G.Planar)
    (j : OccurrenceComponentIndex G) : (occurrenceComponent G j).Planar :=
  ((occurrenceComponentCode G j).planarValid_iff (occurrenceComponentCode_valid G j)).mp
    (components_planarValid _ (occurrenceCode_planarValid G plane) _ (List.get_mem _ j))

/-- The original physical occurrence retained by each component edge. -/
def occurrenceComponentEdge (G : MultiGraph V E) (j : OccurrenceComponentIndex G)
    (i : Fin (occurrenceComponentCode G j).edges.length) : E :=
  (Fintype.equivFin E).symm
    (mixedOccurrenceLabel (occurrenceComponentCode G j) (occurrenceComponentCode_valid G j) i)

/-- Splitting into the computed connected components preserves the
exact product of all contributions, including isolated vertices. -/
theorem labelledPlaneGraphValue_eq_componentProduct {C K : Type} [Fintype C] [CommSemiring K]
    (G : MultiGraph V E) (W : E → Matrix C C K) :
    labelledPlaneGraphValue G W = ∏ j : OccurrenceComponentIndex G,
      labelledPlaneGraphValue (occurrenceComponent G j) (W ∘ occurrenceComponentEdge G j) := by
  let g := occurrenceCode G
  let tables (i : Fin (Fintype.card E)) := W ((Fintype.equivFin E).symm i)
  let U : Fin 0 → C → K := Fin.elim0
  calc
    _ = g.totalEvaluation tables U (fun _ => 1) := by
      apply Eq.trans ?_ (mixedTotalValue_eq_occurrenceValue g (occurrenceCode_valid G) tables).symm
      apply labelledPlaneGraphValue_incidenceEquiv G _ (occurrenceCodeIncidence G)
      intro e
      change W ((Fintype.equivFin E).symm
        (mixedOccurrenceLabel (occurrenceCode G) (occurrenceCode_valid G) ((occurrenceCodeIncidence G).edge e))) = W e
      rw [occurrenceCode_label, Equiv.symm_apply_apply]
    _ = ((components g).map (MixedCode.totalEvaluation tables U (fun _ => 1))).prod := by
      rw [MixedCode.totalEvaluation_valid _ _ _ _ (occurrenceCode_valid G)]
      exact evaluate_components g (occurrenceCode_valid G) tables U (fun _ => 1)
    _ = _ := by
      rw [← Fin.prod_univ_fun_getElem (components g)]
      apply Finset.prod_congr rfl
      intro j _
      exact mixedTotalValue_eq_occurrenceValue _ (occurrenceComponentCode_valid G j) tables

end SymPlGH
