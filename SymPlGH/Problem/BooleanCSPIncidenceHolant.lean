module

public import SymPlGH.Problem.BooleanCSPIncidenceSemantics
public import SymPlGH.Problem.Holant
public import SymPlGH.Problem.UnitIncidence

/-!
# The bipartite incidence Holant of a Boolean CSP

Each variable has one marker wire and one wire for every literal
constraint occurrence at that variable.  Marker leaves preserve the
choices of isolated variables.  Constraint vertices retain their original
ordered ports, so repeated variable names remain distinct occurrence wires.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped BigOperators Classical

universe u

variable {R : Type u} [CommSemiring R]

theorem degree_one_of_bijective
    {Vertex Edge : Type} [Fintype Vertex] [DecidableEq Edge]
    (arity : Vertex → ℕ)
    (edgeAt : (vertex : Vertex) → Fin (arity vertex) → Edge)
    (h : Function.Bijective
      (EdgeCSP.portIncidenceMap arity edgeAt))
    (edge : Edge) :
    EdgeCSP.incidenceDegree arity edgeAt edge = 1 := by
  classical
  let fiber :=
    {slot : Σ vertex : Vertex, Fin (arity vertex) //
      EdgeCSP.portIncidenceMap arity edgeAt slot = edge}
  let split :
      (Σ vertex : Vertex,
        {port : Fin (arity vertex) // edgeAt vertex port = edge}) ≃ fiber := {
    toFun slot := ⟨⟨slot.1, slot.2.1⟩, slot.2.2⟩
    invFun slot := ⟨slot.1.1, ⟨slot.1.2, slot.2⟩⟩
    left_inv := by rintro ⟨vertex, ⟨port, hport⟩⟩; rfl
    right_inv := by rintro ⟨⟨vertex, port⟩, hport⟩; rfl }
  obtain ⟨chosen, hchosen⟩ := h.2 edge
  have hfiber : Fintype.card fiber = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨chosen, hchosen⟩, ?_⟩
    intro other
    apply Subtype.ext
    exact h.1 (other.2.trans hchosen.symm)
  calc
    EdgeCSP.incidenceDegree arity edgeAt edge =
        Fintype.card (Σ vertex : Vertex,
          {port : Fin (arity vertex) // edgeAt vertex port = edge}) := by
      simp only [EdgeCSP.incidenceDegree, Fintype.card_sigma]
    _ = Fintype.card fiber := Fintype.card_congr split
    _ = 1 := hfiber

/-- Wires of the bipartite incidence graph: one marker per variable and
one wire per literal constraint port. -/
abbrev BooleanIncidenceWire (problem : WeightedInstance R 2) :=
  problem.Variable ⊕ BooleanOccurrencePort problem

omit [CommSemiring R] in
/-- The incidence construction uses one marker wire per variable and
one wire per literal constraint port. -/
theorem booleanIncidenceWire_card
    (problem : WeightedInstance R 2) :
    Fintype.card (BooleanIncidenceWire problem) =
      Fintype.card problem.Variable +
        ∑ constraint : problem.Constraint, problem.arity constraint := by
  classical
  simp [BooleanIncidenceWire, BooleanOccurrencePort,
    Fintype.card_sum, Fintype.card_sigma]

/-- Local ports of the copy vertex for a given variable. -/
abbrev BooleanCopySlot
    (problem : WeightedInstance R 2) (v : problem.Variable) :=
  Unit ⊕ {port : BooleanOccurrencePort problem //
    port.variable problem = v}

/-- A supplied cyclic ordering of every variable-copy vertex.  Choosing
this from a planar incidence embedding retains that embedding's order. -/
abbrev BooleanCopyPortOrder
    (problem : WeightedInstance R 2) :=
  (v : problem.Variable) →
    BooleanCopySlot problem v ≃
      Fin (Fintype.card (BooleanCopySlot problem v))

/-- The arity of the copy vertex of a variable: its number of copy slots. -/
noncomputable def booleanLeftArity
    (problem : WeightedInstance R 2) (v : problem.Variable) : ℕ :=
  Fintype.card (BooleanCopySlot problem v)

/-- The wire at a port of the copy vertex of a variable. -/
noncomputable def booleanLeftWire
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem)
    (v : problem.Variable)
    (port : Fin (booleanLeftArity problem v)) :
    BooleanIncidenceWire problem :=
  match (order v).symm port with
  | Sum.inl _ => Sum.inl v
  | Sum.inr occurrence => Sum.inr occurrence.1

/-- The left copy tensor checks every occurrence against the marker.
The extra marker port gives a unary tensor when the variable is isolated. -/
noncomputable def booleanLeftSignature
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem)
    (v : problem.Variable) :
    Signature R 2 (booleanLeftArity problem v) :=
  fun assignment =>
    if ∀ occurrence : {port : BooleanOccurrencePort problem //
        port.variable problem = v},
      assignment (order v (Sum.inr occurrence)) =
        assignment (order v (Sum.inl ()))
    then 1 else 0

/-- The arity of a right vertex: the arity of its constraint, or one for a variable's unary. -/
def booleanRightArity
    (problem : WeightedInstance R 2) :
    problem.Constraint ⊕ problem.Variable → ℕ
  | Sum.inl constraint => problem.arity constraint
  | Sum.inr _ => 1

/-- The wire at a port of a right vertex. -/
def booleanRightWire
    (problem : WeightedInstance R 2)
    (vertex : problem.Constraint ⊕ problem.Variable)
    (port : Fin (booleanRightArity problem vertex)) :
    BooleanIncidenceWire problem :=
  match vertex with
  | Sum.inl constraint => Sum.inr ⟨constraint, port⟩
  | Sum.inr v => Sum.inl v

/-- The signature of a right vertex. -/
def booleanRightSignature
    (problem : WeightedInstance R 2)
    (vertex : problem.Constraint ⊕ problem.Variable) :
    Signature R 2 (booleanRightArity problem vertex) :=
  match vertex with
  | Sum.inl constraint => problem.signature constraint
  | Sum.inr _ => fun _ => 1

private noncomputable def booleanTypedLeftPortEquiv
    (problem : WeightedInstance R 2) :
    (Σ v : problem.Variable, BooleanCopySlot problem v) ≃
      BooleanIncidenceWire problem where
  toFun
    | ⟨v, Sum.inl _⟩ => Sum.inl v
    | ⟨_, Sum.inr occurrence⟩ => Sum.inr occurrence.1
  invFun
    | Sum.inl v => ⟨v, Sum.inl ()⟩
    | Sum.inr port =>
        ⟨port.variable problem, Sum.inr ⟨port, rfl⟩⟩
  left_inv := by
    rintro ⟨v, slot⟩
    cases slot with
    | inl marker => cases marker; rfl
    | inr occurrence =>
        cases occurrence with
        | mk port hport =>
            dsimp
            cases hport
            rfl
  right_inv := by
    intro edge
    cases edge with
    | inl v => rfl
    | inr port => rfl

private noncomputable def booleanLeftPortEquiv
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem) :
    (Σ v : problem.Variable,
      Fin (booleanLeftArity problem v)) ≃
      BooleanIncidenceWire problem :=
  (Equiv.sigmaCongrRight fun v =>
    (order v).symm).trans
      (booleanTypedLeftPortEquiv problem)

omit [CommSemiring R] in
private theorem booleanLeftPortEquiv_apply
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem)
    (slot : Σ v : problem.Variable,
      Fin (booleanLeftArity problem v)) :
    booleanLeftPortEquiv problem order slot =
      EdgeCSP.portIncidenceMap
        (booleanLeftArity problem) (booleanLeftWire problem order) slot := by
  cases slot with
  | mk v port =>
      change (booleanTypedLeftPortEquiv problem)
          ⟨v, (order v).symm port⟩ =
        booleanLeftWire problem order v port
      cases h : (order v).symm port with
      | inl marker =>
          cases marker
          simp [booleanTypedLeftPortEquiv, booleanLeftWire, h]
      | inr occurrence =>
          simp [booleanTypedLeftPortEquiv, booleanLeftWire, h]

omit [CommSemiring R] in
theorem booleanLeftWire_bijective
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem) :
    Function.Bijective
      (EdgeCSP.portIncidenceMap
        (booleanLeftArity problem) (booleanLeftWire problem order)) := by
  classical
  convert (booleanLeftPortEquiv problem order).bijective using 1
  funext slot
  exact (booleanLeftPortEquiv_apply problem order slot).symm

omit [CommSemiring R] in
theorem booleanRightWire_bijective
    (problem : WeightedInstance R 2) :
    Function.Bijective
      (EdgeCSP.portIncidenceMap
        (booleanRightArity problem) (booleanRightWire problem)) := by
  classical
  constructor
  · rintro ⟨vertex, port⟩ ⟨otherVertex, otherPort⟩ h
    cases vertex with
    | inl c =>
        cases otherVertex with
        | inl k =>
            have hpair : (⟨c, port⟩ : BooleanOccurrencePort problem) =
                ⟨k, otherPort⟩ := by
              simpa [EdgeCSP.portIncidenceMap,
                booleanRightWire] using h
            cases hpair
            rfl
        | inr v =>
            cases port
            simp [EdgeCSP.portIncidenceMap,
              booleanRightWire] at h
    | inr v =>
        cases otherVertex with
        | inl k =>
            simp [EdgeCSP.portIncidenceMap,
              booleanRightWire] at h
        | inr w =>
            have hv : v = w := by
              simpa [EdgeCSP.portIncidenceMap,
                booleanRightWire] using h
            subst w
            have hp : port = otherPort := by
              apply Fin.ext
              have hfirst : port.val < 1 := port.isLt
              have hsecond : otherPort.val < 1 := otherPort.isLt
              omega
            cases hp
            rfl
  · intro edge
    cases edge with
    | inl v =>
        exact ⟨⟨Sum.inr v,
          show Fin (booleanRightArity problem (Sum.inr v))
            from (0 : Fin 1)⟩, rfl⟩
    | inr port =>
        exact ⟨⟨Sum.inl port.1, port.2⟩, rfl⟩

/-- A genuine bipartite Holant instance with one edge at every port
on each shore. -/
noncomputable def booleanIncidenceHolant
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem) :
    Holant.BipartiteWeightedInstance R 2 where
  LeftVertex := problem.Variable
  RightVertex := problem.Constraint ⊕ problem.Variable
  Edge := BooleanIncidenceWire problem
  leftArity := booleanLeftArity problem
  rightArity := booleanRightArity problem
  leftSignature := booleanLeftSignature problem order
  rightSignature := booleanRightSignature problem
  leftEdgeAt := booleanLeftWire problem order
  rightEdgeAt := booleanRightWire problem
  leftIncidence := degree_one_of_bijective
    (booleanLeftArity problem) (booleanLeftWire problem order)
    (booleanLeftWire_bijective problem order)
  rightIncidence := degree_one_of_bijective
    (booleanRightArity problem) (booleanRightWire problem)
    (booleanRightWire_bijective problem)

omit [CommSemiring R] in
private theorem booleanLeftWire_marker
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem)
    (v : problem.Variable) :
    booleanLeftWire problem order v
        (order v (Sum.inl ())) =
      Sum.inl v := by
  simp [booleanLeftWire]

omit [CommSemiring R] in
private theorem booleanLeftWire_occurrence
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem)
    (v : problem.Variable)
    (occurrence : {port : BooleanOccurrencePort problem //
      port.variable problem = v}) :
    booleanLeftWire problem order v
        (order v (Sum.inr occurrence)) =
      Sum.inr occurrence.1 := by
  simp [booleanLeftWire]

/-- At one variable vertex the actual ordered copy tensor is precisely
the marker and occurrence consistency factor. -/
theorem booleanLeftSignature_on_wire
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem)
    (v : problem.Variable)
    (assignment : BooleanIncidenceWire problem → Domain 2) :
    booleanLeftSignature problem order v
        (fun port => assignment (booleanLeftWire problem order v port)) =
      booleanCopyFactor problem
        (fun w => assignment (Sum.inl w))
        (fun port => assignment (Sum.inr port)) v := by
  classical
  unfold booleanLeftSignature booleanCopyFactor
  simp only [booleanLeftWire_marker, booleanLeftWire_occurrence]
  have hiff :
      (∀ occurrence : {port : BooleanOccurrencePort problem //
          port.variable problem = v},
        assignment (Sum.inr occurrence.1) = assignment (Sum.inl v)) ↔
      (∀ port : BooleanOccurrencePort problem,
        port.variable problem = v →
          assignment (Sum.inr port) = assignment (Sum.inl v)) := by
    constructor
    · intro h port hport
      exact h ⟨port, hport⟩
    · intro h occurrence
      exact h occurrence.1 occurrence.2
  simp only [hiff]

/-- Constraint and marker leaves give exactly the original product of
literal occurrence factors. -/
theorem booleanIncidenceHolant_rightWeight
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem)
    (assignment : BooleanIncidenceWire problem → Domain 2) :
    (booleanIncidenceHolant problem order).rightAssignmentWeight assignment =
      booleanOccurrenceWeight problem
        (fun port => assignment (Sum.inr port)) := by
  classical
  unfold Holant.BipartiteWeightedInstance.rightAssignmentWeight
  change (∏ vertex : problem.Constraint ⊕ problem.Variable,
      booleanRightSignature problem vertex
        (fun port => assignment (booleanRightWire problem vertex port))) = _
  rw [Fintype.prod_sum_type]
  simp [booleanRightSignature, booleanRightWire,
    booleanOccurrenceWeight]
  rfl

/-- The product of actual variable-copy tensors is the semantic
copy-factor product. -/
theorem booleanIncidenceHolant_leftWeight
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem)
    (assignment : BooleanIncidenceWire problem → Domain 2) :
    (booleanIncidenceHolant problem order).leftAssignmentWeight assignment =
      ∏ v : problem.Variable,
        booleanCopyFactor problem
          (fun w => assignment (Sum.inl w))
          (fun port => assignment (Sum.inr port)) v := by
  classical
  unfold Holant.BipartiteWeightedInstance.leftAssignmentWeight
  apply Finset.prod_congr rfl
  intro v _
  exact booleanLeftSignature_on_wire problem order v assignment

/-- A genuine bipartite incidence Holant has exactly the Boolean CSP
partition function, including isolated variables, repeated scope entries,
and nullary constraint factors. -/
theorem booleanIncidenceHolant_partitionFunction
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem) :
    (booleanIncidenceHolant problem order).partitionFunction =
      problem.partitionFunction := by
  classical
  calc
    (booleanIncidenceHolant problem order).partitionFunction =
        ∑ assignment : BooleanIncidenceWire problem → Domain 2,
          (∏ v : problem.Variable,
            booleanCopyFactor problem
              (fun w => assignment (Sum.inl w))
              (fun port => assignment (Sum.inr port)) v) *
            booleanOccurrenceWeight problem
              (fun port => assignment (Sum.inr port)) := by
      change (∑ assignment : BooleanIncidenceWire problem → Domain 2,
          (booleanIncidenceHolant problem order).leftAssignmentWeight assignment *
            (booleanIncidenceHolant problem order).rightAssignmentWeight assignment) = _
      apply Finset.sum_congr rfl
      intro assignment _
      rw [booleanIncidenceHolant_leftWeight,
        booleanIncidenceHolant_rightWeight]
    _ = booleanIncidencePartition problem := by
      calc
        _ = ∑ pair : (problem.Variable → Domain 2) ×
              (BooleanOccurrencePort problem → Domain 2),
              (∏ v : problem.Variable,
                booleanCopyFactor problem pair.1 pair.2 v) *
                booleanOccurrenceWeight problem pair.2 := by
          apply Fintype.sum_equiv
            (Equiv.sumArrowEquivProdArrow
              problem.Variable (BooleanOccurrencePort problem) (Domain 2))
          intro assignment
          rfl
        _ = booleanIncidencePartition problem := by
          rw [Fintype.sum_prod_type]
          rfl
    _ = problem.partitionFunction :=
      booleanIncidencePartition_eq_partitionFunction problem

end SymPlGH.Problem.CSP
