module

public import SymPlGH.Problem.ShoreRestrictionValue
public import SymPlGH.Problem.TwoSorted.TwoSortedCouponCountConnectivity

/-!
# Terminal-free components and periodic boundary values

All vertices reachable from the ordered terminals form a closed
selection. The other components contribute one scalar, independent
of the boundary assignment. Complete the residue law on the retained
components using their terminals as free vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.Algorithm.Pfaffian

/-- The vertices on both shores of a graph code. -/
abbrev ShoreVertices (g : GraphCode) := Fin g.leftVertices ⊕ Fin g.rightVertices

/-- Every component contains a specified terminal, including components
of single vertices. -/
def PlaneInput.ReachesBoundary (input : PlaneInput) {n : ℕ}
    (ports : Fin n ↪ ShoreVertices input.val) : Prop :=
  let G := input.val.toGraph (Classical.choose input.property)
  ∀ v, ∃ terminal ∈ Set.range ports, Relation.EqvGen (EndpointStep G.src G.dst) v terminal

/-- Replicating edge occurrences keeps every vertex reaching the boundary. -/
theorem PlaneInput.ReachesBoundary.replicateEdgeOccurrences {input : PlaneInput} {n : ℕ}
    {ports : Fin n ↪ ShoreVertices input.val} (reaches : input.ReachesBoundary ports)
    (count : Fin input.val.edges.length → ℕ) (positive : ∀ e, 0 < count e) :
    (input.replicateEdgeOccurrences count).ReachesBoundary ports := by
  intro v
  obtain ⟨terminal,at_boundary,path⟩ := reaches v
  exact ⟨terminal,at_boundary,
    input.val.eqvGen_replicateEdgeOccurrences (Classical.choose input.property) count positive path⟩

namespace GraphCode.ClosedSelection

variable {g : GraphCode} {valid : g.Valid}

/-- The closed selection of the vertices reachable from the ports. -/
def ofReachablePorts {n : ℕ} (ports : Fin n → ShoreVertices g) : g.ClosedSelection valid where
  vertices := { v | ∃ i, Relation.EqvGen (EndpointStep (g.toGraph valid).src (g.toGraph valid).dst) v (ports i) }
  edgeClosed e := by
    have step := Relation.EqvGen.rel _ _ (show EndpointStep (g.toGraph valid).src (g.toGraph valid).dst
      ((g.toGraph valid).src e) ((g.toGraph valid).dst e) from ⟨e,rfl,rfl⟩)
    exact ⟨fun ⟨i, h⟩ => ⟨i, .trans _ _ _ (.symm _ _ step) h⟩,
      fun ⟨i, h⟩ => ⟨i, .trans _ _ _ step h⟩⟩

/-- Every port lies in the component set it generates. -/
theorem port_mem_ofReachablePorts {n : ℕ} (ports : Fin n → ShoreVertices g) (i : Fin n) :
    ports i ∈ (ofReachablePorts (valid := valid) ports).vertices :=
  ⟨i, .refl _⟩

/-- The ports restricted to a closed selection. -/
def restrictedPorts (S : g.ClosedSelection valid) {n : ℕ} (ports : Fin n ↪ ShoreVertices g)
    (mem : ∀ i, ports i ∈ S.vertices) : Fin n ↪ ShoreVertices S.code where
  toFun i := Classical.choose (S.exists_vertexLift (mem i))
  inj' := by
    intro i j eq
    apply ports.injective
    exact (Classical.choose_spec (S.exists_vertexLift (mem i))).symm.trans
      ((congrArg S.vertexLift eq).trans (Classical.choose_spec (S.exists_vertexLift (mem j))))

/-- The restricted ports lift to the original ports. -/
@[simp] theorem vertexLift_restrictedPorts (S : g.ClosedSelection valid) {n : ℕ}
    (ports : Fin n ↪ ShoreVertices g) (mem : ∀ i, ports i ∈ S.vertices) (i : Fin n) :
    S.vertexLift (S.restrictedPorts ports mem i) = ports i :=
  Classical.choose_spec (S.exists_vertexLift (mem i))

/-- The restriction to components keeps the boundary ordered. -/
theorem restrict_orderedBoundary (input : PlaneInput)
    (S : input.val.ClosedSelection (Classical.choose input.property))
    {n : ℕ} (ports : Fin n ↪ ShoreVertices input.val) (mem : ∀ i, ports i ∈ S.vertices)
    (drawing : input.HasOrderedBoundary ports) :
    (S.planeInput (Classical.choose_spec input.property)).HasOrderedBoundary
      (S.restrictedPorts ports mem) := by
  obtain ⟨d, point, edge, atAxis, ordered⟩ := drawing
  refine ⟨S.restrictDrawing d, fun v => point (S.vertexLift v),
    fun e t ht => edge (S.edgeLift e) t ht, ?_, ?_⟩
  · intro i
    change (d.point (S.vertexLift (S.restrictedPorts ports mem i))).2 = 0
    rw [S.vertexLift_restrictedPorts]
    exact atAxis i
  · intro i j hij
    change (d.point (S.vertexLift (S.restrictedPorts ports mem i))).1 <
      (d.point (S.vertexLift (S.restrictedPorts ports mem j))).1
    rw [S.vertexLift_restrictedPorts, S.vertexLift_restrictedPorts]
    exact ordered hij

end GraphCode.ClosedSelection

variable {l r : ℕ} {P : Presentation l r}

/-- The restriction to components satisfies the residue law off the boundary. -/
theorem ResiduePalette.restrict_lawOffBoundary (R : ResiduePalette P) (input : FieldedInput P)
    (S : input.graph.val.ClosedSelection (Classical.choose input.graph.property))
    {n : ℕ} (ports : Fin n ↪ ShoreVertices input.graph.val) (mem : ∀ i, ports i ∈ S.vertices)
    (law : R.LawOffBoundary input (Set.range ports)) :
    R.LawOffBoundary (input.restrictToComponents S) (Set.range (S.restrictedPorts ports mem)) := by
  constructor
  · intro v interior
    have oldInterior : Sum.inl (S.leftNumbering v).val ∉ Set.range ports := by
      rintro ⟨i, hi⟩
      apply interior
      refine ⟨i, S.vertexLift.injective ?_⟩
      exact (S.vertexLift_restrictedPorts ports mem i).trans hi
    change ((input.leftMarks (S.leftNumbering v).val).map R.left_grade).sum % R.leftOrder =
      S.code.leftDegree v % R.leftOrder
    exact (law.1 _ oldInterior).trans (congrArg (· % R.leftOrder) (S.leftDegree v)).symm
  · intro v interior
    have oldInterior : Sum.inr (S.rightNumbering v).val ∉ Set.range ports := by
      rintro ⟨i, hi⟩
      apply interior
      refine ⟨i, S.vertexLift.injective ?_⟩
      exact (S.vertexLift_restrictedPorts ports mem i).trans hi
    change ((input.rightMarks (S.rightNumbering v).val).map R.right_grade).sum % R.rightOrder =
      S.code.rightDegree v % R.rightOrder
    exact (law.2 _ oldInterior).trans (congrArg (· % R.rightOrder) (S.rightDegree v)).symm

/-- Any open local graph can be strengthened at the same ordered ports
up to a scalar independent of the boundary colour assignment. Pin arrays
are read at their original sites via the two shore embeddings. -/
theorem exists_ordered_periodCompletion_reachingBoundary_with_markRows (R : ResiduePalette P) (period : ℕ)
    (input : FieldedInput P) {n : ℕ}
    (ports : Fin n ↪ ShoreVertices input.graph.val)
    (drawing : input.graph.HasOrderedBoundary ports)
    (periodic : ∀ x y, P.block x y ^ period = 1)
    (law : (R.phaseLoosened period).LawOffBoundary input (Set.range ports)) :
    ∃ (out : FieldedInput P) (outPorts : Fin n ↪ ShoreVertices out.graph.val)
      (left : Fin out.graph.val.leftVertices ↪ Fin input.graph.val.leftVertices)
      (right : Fin out.graph.val.rightVertices ↪ Fin input.graph.val.rightVertices)
      (scale : P.field.K),
      out.graph.HasOrderedBoundary outPorts ∧ out.graph.ReachesBoundary outPorts ∧
      R.LawOffBoundary out (Set.range outPorts) ∧
      (∀ i, Sum.map left right (outPorts i) = ports i) ∧
      (∀ v, out.leftMarks v = input.leftMarks (left v)) ∧
      (∀ v, out.rightMarks v = input.rightMarks (right v)) ∧
      ∀ (leftPin : Fin input.graph.val.leftVertices → Option (Fin l))
        (rightPin : Fin input.graph.val.rightVertices → Option (Fin r)),
        (∀ v, Sum.inl v ∉ Set.range ports → leftPin v = none) →
        (∀ v, Sum.inr v ∉ Set.range ports → rightPin v = none) →
        input.pinnedValue leftPin rightPin =
          scale * out.pinnedValue (leftPin ∘ left) (rightPin ∘ right) := by
  let g := input.graph.val
  let valid := Classical.choose input.graph.property
  let S := GraphCode.ClosedSelection.ofReachablePorts (g := g) (valid := valid) ports
  have mem (i : Fin n) : ports i ∈ S.vertices :=
    GraphCode.ClosedSelection.port_mem_ofReachablePorts ports i
  let ports' := S.restrictedPorts ports mem
  let kept := input.restrictToComponents S
  let discarded := input.restrictToComponents S.complement
  have keptDrawing : kept.graph.HasOrderedBoundary ports' :=
    S.restrict_orderedBoundary input.graph ports mem drawing
  have keptLaw : (R.phaseLoosened period).LawOffBoundary kept (Set.range ports') :=
    (R.phaseLoosened period).restrict_lawOffBoundary input S ports mem law
  have reaches (v : ShoreVertices kept.graph.val) : ∃ terminal ∈ Set.range ports',
      Relation.EqvGen
        (EndpointStep
          (kept.graph.val.toGraph (Classical.choose kept.graph.property)).src
          (kept.graph.val.toGraph (Classical.choose kept.graph.property)).dst) v terminal := by
    obtain ⟨i, path⟩ := S.vertexLift_mem v
    refine ⟨ports' i, ⟨i,rfl⟩, S.lift_reachability ?_⟩
    rw [show S.vertexLift (ports' i) = ports i from S.vertexLift_restrictedPorts ports mem i]
    exact path
  obtain ⟨extra, _, order, keptLawStrong, same⟩ :=
    exists_ordered_periodCompletion R period kept ports' keptDrawing periodic keptLaw reaches
  let out := kept.replicateEdgeOccurrences (fun e => 1 + period * extra e)
  let left := S.leftNumbering.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let right := S.rightNumbering.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let scale := discarded.pinnedValue (fun _ => none) (fun _ => none)
  have outReaches : out.graph.ReachesBoundary ports' :=
    PlaneInput.ReachesBoundary.replicateEdgeOccurrences reaches
      (fun e => 1 + period * extra e) (fun _ => by omega)
  refine ⟨out, ports', left, right, scale, order, outReaches, keptLawStrong,
    ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · exact S.vertexLift_restrictedPorts ports mem
  · intro leftPin rightPin leftFree rightFree
    have discardedLeftPins : (fun v => leftPin (S.complement.leftNumbering v).val) =
        (fun _ => none) := by
      funext v
      apply leftFree
      rintro ⟨i, hi⟩
      have h := (S.complement.leftNumbering v).property
      exact h (hi ▸ mem i)
    have discardedRightPins : (fun v => rightPin (S.complement.rightNumbering v).val) =
        (fun _ => none) := by
      funext v
      apply rightFree
      rintro ⟨i, hi⟩
      have h := (S.complement.rightNumbering v).property
      exact h (hi ▸ mem i)
    calc
      _ = kept.pinnedValue (leftPin ∘ left) (rightPin ∘ right) * scale := by
        have split := input.pinnedValue_componentProduct S leftPin rightPin
        have scalar := congrArg₂ discarded.pinnedValue discardedLeftPins discardedRightPins
        exact split.trans (congrArg (kept.pinnedValue (leftPin ∘ left) (rightPin ∘ right) * ·) scalar)
      _ = scale * out.pinnedValue (leftPin ∘ left) (rightPin ∘ right) :=
        (mul_comm _ _).trans (congrArg (scale * ·) (same (leftPin ∘ left) (rightPin ∘ right)).symm)

end SymPlGH.TwoSorted
