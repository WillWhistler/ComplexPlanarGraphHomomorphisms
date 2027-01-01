module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidencePlanarInput

/-!
# A literal public code for Boolean CSP incidence

Every variable gets one copy row and one marker edge.  Every constraint
port gets its own occurrence edge, even when a variable repeats in a
scope.  The resource record names actual palette labels and checks the
tables at those labels.  A fixed finite palette can satisfy this direct
resource for an input only if it contains the copy arities appearing in
that input; arbitrary-degree inputs require separate finite copy gadgets.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)

/-- Exact palette resources for the direct one-copy-row-per-variable
encoding.  Copy arities can vary with the input, so this is an
input-specific finite-palette hypothesis. -/
structure BooleanCSPDirectPaletteResource where
  copyLabel : problem.Variable → Fin palette.left.length
  copyArity : ∀ v : problem.Variable,
    (palette.left.get (copyLabel v)).arity =
      booleanLeftArity problem v
  copyTable : ∀ v : problem.Variable,
    ∀ states : Fin (booleanLeftArity problem v) → Fin 2,
      (palette.left.get (copyLabel v)).table
          (fun i => states (Fin.cast (copyArity v) i)) =
        booleanLeftSignature problem order v states
  constraintLabel : problem.Constraint → Fin palette.right.length
  constraintArity : ∀ c : problem.Constraint,
    (palette.right.get (constraintLabel c)).arity = problem.arity c
  constraintTable : ∀ c : problem.Constraint,
    ∀ states : Fin (problem.arity c) → Fin 2,
      (palette.right.get (constraintLabel c)).table
          (fun i => states (Fin.cast (constraintArity c) i)) =
        problem.signature c states
  markerLabel : Fin palette.right.length
  markerArity : (palette.right.get markerLabel).arity = 1
  markerTable : ∀ states : Fin 1 → Fin 2,
    (palette.right.get markerLabel).table
        (fun i => states (Fin.cast markerArity i)) = 1

/-- Number incidence wires with all literal occurrences first and all
marker edges afterward.  This matches the two-dart append convention of
the marker surgery. -/
noncomputable def BooleanCSPIncidenceCodeOrder.wireIndex
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    BooleanIncidenceWire problem ≃
      Fin (Fintype.card (BooleanOccurrencePort problem) +
        Fintype.card problem.Variable) :=
  (Equiv.sumComm problem.Variable (BooleanOccurrencePort problem)).trans
    ((Equiv.sumCongr numbering.occurrenceIndex
      numbering.variableIndex).trans finSumFinEquiv)

/-- Right vertices are numbered as constraints followed by marker
leaves. -/
noncomputable def BooleanCSPIncidenceCodeOrder.rightVertexIndex
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    (problem.Constraint ⊕ problem.Variable) ≃
      Fin (Fintype.card problem.Constraint +
        Fintype.card problem.Variable) :=
  (Equiv.sumCongr numbering.constraintIndex
    numbering.variableIndex).trans finSumFinEquiv

omit [CommSemiring R] in
/-- Occurrence edges are numbered first, in the order of the occurrence ports. -/
theorem BooleanCSPIncidenceCodeOrder.wireIndex_occurrence
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (port : BooleanOccurrencePort problem) :
    numbering.wireIndex problem (Sum.inr port) =
      Fin.castAdd (Fintype.card problem.Variable)
        (numbering.occurrenceIndex port) := rfl

omit [CommSemiring R] in
/-- Marker edges are numbered after the occurrence edges, in variable order. -/
theorem BooleanCSPIncidenceCodeOrder.wireIndex_marker
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v : problem.Variable) :
    numbering.wireIndex problem (Sum.inl v) =
      Fin.natAdd (Fintype.card (BooleanOccurrencePort problem))
        (numbering.variableIndex v) := rfl

/-- One actual right-palette label for every constraint or marker leaf. -/
def BooleanCSPDirectPaletteResource.rightLabel
    (resource : BooleanCSPDirectPaletteResource
      problem order palette) :
    problem.Constraint ⊕ problem.Variable → Fin palette.right.length
  | .inl c => resource.constraintLabel c
  | .inr _ => resource.markerLabel

/-- The physical right label has the arity required by its vertex. -/
theorem BooleanCSPDirectPaletteResource.rightArity
    (resource : BooleanCSPDirectPaletteResource
      problem order palette)
    (vertex : problem.Constraint ⊕ problem.Variable) :
    (palette.right.get (resource.rightLabel problem order palette vertex)).arity =
      booleanRightArity problem vertex := by
  cases vertex with
  | inl c => exact resource.constraintArity c
  | inr v => exact resource.markerArity

/-- The right table of a direct palette resource at a vertex is the constraint table or the marker
    table it represents. -/
theorem BooleanCSPDirectPaletteResource.rightTable
    (resource : BooleanCSPDirectPaletteResource
      problem order palette)
    (vertex : problem.Constraint ⊕ problem.Variable)
    (states : Fin (booleanRightArity problem vertex) → Fin 2) :
    (palette.right.get
      (resource.rightLabel problem order palette vertex)).table
      (fun i => states (Fin.cast
        (resource.rightArity problem order palette vertex) i)) =
      booleanRightSignature problem vertex states := by
  cases vertex with
  | inl c => exact resource.constraintTable c states
  | inr v => exact resource.markerTable states

/-- A literal, numbered public bipartite code over the fixed palette.
Its geometry is independent of the palette tables. -/
noncomputable def BooleanCSPIncidenceCodeOrder.physicalTargetCode
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (resource : BooleanCSPDirectPaletteResource
      problem order palette) : RawCode where
  edgeCount := Fintype.card (BooleanOccurrencePort problem) +
    Fintype.card problem.Variable
  left := List.ofFn fun row : Fin (Fintype.card problem.Variable) =>
    let v := numbering.variableIndex.symm row
    { label := (resource.copyLabel v).val
      ports := List.ofFn fun port : Fin (booleanLeftArity problem v) =>
        numbering.wireIndex problem
          (booleanLeftWire problem order v port) }
  right := List.ofFn fun row : Fin
      (Fintype.card problem.Constraint + Fintype.card problem.Variable) =>
    let vertex := (numbering.rightVertexIndex problem).symm row
    { label := (resource.rightLabel problem order palette vertex).val
      ports := List.ofFn fun port : Fin (booleanRightArity problem vertex) =>
        numbering.wireIndex problem
          (booleanRightWire problem vertex port) }

/-- The left row-major positions are the physical incidence wires. -/
noncomputable def BooleanCSPIncidenceCodeOrder.physicalLeftPositionEquiv
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    (Σ row : Fin (Fintype.card problem.Variable),
      Fin (booleanLeftArity problem
        (numbering.variableIndex.symm row))) ≃
      Fin (Fintype.card (BooleanOccurrencePort problem) +
        Fintype.card problem.Variable) :=
  (Equiv.sigmaCongrLeft numbering.variableIndex.symm).trans
    ((Equiv.ofBijective
      (EdgeCSP.portIncidenceMap
        (booleanLeftArity problem) (booleanLeftWire problem order))
      (EdgeCSP.portIncidenceMap_bijective_of_hasDegree_one
        (booleanLeftArity problem) (booleanLeftWire problem order)
        (booleanIncidenceHolant problem order).leftIncidence)).trans
      (numbering.wireIndex problem))

/-- The right row-major positions are the same wires. -/
noncomputable def BooleanCSPIncidenceCodeOrder.physicalRightPositionEquiv
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    (Σ row : Fin
      (Fintype.card problem.Constraint + Fintype.card problem.Variable),
      Fin (booleanRightArity problem
        ((numbering.rightVertexIndex problem).symm row))) ≃
      Fin (Fintype.card (BooleanOccurrencePort problem) +
        Fintype.card problem.Variable) :=
  (Equiv.sigmaCongrLeft (numbering.rightVertexIndex problem).symm).trans
    ((Equiv.ofBijective
      (EdgeCSP.portIncidenceMap
        (booleanRightArity problem) (booleanRightWire problem))
      (EdgeCSP.portIncidenceMap_bijective_of_hasDegree_one
        (booleanRightArity problem) (booleanRightWire problem)
        (booleanIncidenceHolant problem order).rightIncidence)).trans
      (numbering.wireIndex problem))

/-- Every physical edge appears at exactly one variable-copy port. -/
theorem BooleanCSPIncidenceCodeOrder.physical_left_incidence
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (resource : BooleanCSPDirectPaletteResource
      problem order palette)
    (edge : Fin (numbering.physicalTargetCode
      problem order palette resource).edgeCount) :
    (sidePorts (numbering.physicalTargetCode
      problem order palette resource).left).count edge = 1 := by
  have hcount := SymPlGH.Encoding.count_flatten_of_sigma_equiv
    (fun row : Fin (Fintype.card problem.Variable) =>
      booleanLeftArity problem (numbering.variableIndex.symm row))
    (numbering.physicalLeftPositionEquiv problem order) edge
  have hnumbering
      (row : Fin (Fintype.card problem.Variable))
      (port : Fin (booleanLeftArity problem
        (numbering.variableIndex.symm row))) :
      (numbering.physicalLeftPositionEquiv problem order)
          ⟨row, port⟩ =
        numbering.wireIndex problem
          (booleanLeftWire problem order
            (numbering.variableIndex.symm row) port) := rfl
  have hports :
      sidePorts (numbering.physicalTargetCode
        problem order palette resource).left =
        (List.ofFn fun row : Fin (Fintype.card problem.Variable) =>
          List.ofFn fun port : Fin (booleanLeftArity problem
            (numbering.variableIndex.symm row)) =>
            (numbering.physicalLeftPositionEquiv problem order)
              ⟨row, port⟩).flatten := by
    simp [sidePorts,
      BooleanCSPIncidenceCodeOrder.physicalTargetCode,
      hnumbering, List.flatMap, List.map_ofFn, Function.comp_def]
  rw [hports]
  exact hcount

/-- Every physical edge appears at exactly one constraint or marker
leaf port. -/
theorem BooleanCSPIncidenceCodeOrder.physical_right_incidence
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (resource : BooleanCSPDirectPaletteResource
      problem order palette)
    (edge : Fin (numbering.physicalTargetCode
      problem order palette resource).edgeCount) :
    (sidePorts (numbering.physicalTargetCode
      problem order palette resource).right).count edge = 1 := by
  have hcount := SymPlGH.Encoding.count_flatten_of_sigma_equiv
    (fun row : Fin
      (Fintype.card problem.Constraint + Fintype.card problem.Variable) =>
      booleanRightArity problem
        ((numbering.rightVertexIndex problem).symm row))
    (numbering.physicalRightPositionEquiv problem order) edge
  have hnumbering
      (row : Fin
        (Fintype.card problem.Constraint + Fintype.card problem.Variable))
      (port : Fin (booleanRightArity problem
        ((numbering.rightVertexIndex problem).symm row))) :
      (numbering.physicalRightPositionEquiv problem order)
          ⟨row, port⟩ =
        numbering.wireIndex problem
          (booleanRightWire problem
            ((numbering.rightVertexIndex problem).symm row) port) := rfl
  have hports :
      sidePorts (numbering.physicalTargetCode
        problem order palette resource).right =
        (List.ofFn fun row : Fin
          (Fintype.card problem.Constraint + Fintype.card problem.Variable) =>
          List.ofFn fun port : Fin (booleanRightArity problem
            ((numbering.rightVertexIndex problem).symm row)) =>
            (numbering.physicalRightPositionEquiv problem order)
              ⟨row, port⟩).flatten := by
    simp [sidePorts,
      BooleanCSPIncidenceCodeOrder.physicalTargetCode,
      hnumbering, List.flatMap, List.map_ofFn, Function.comp_def]
  rw [hports]
  exact hcount

/-- The explicit palette resources and the two incidence bijections
make the constructed target a well-formed public query. -/
theorem BooleanCSPIncidenceCodeOrder.physical_target_well_formed
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (resource : BooleanCSPDirectPaletteResource
      problem order palette) :
    (numbering.physicalTargetCode
      problem order palette resource).WellFormed palette := by
  refine ⟨?_, ?_,
    numbering.physical_left_incidence problem order palette resource,
    numbering.physical_right_incidence problem order palette resource⟩
  · intro row hrow
    change row ∈ List.ofFn
      (fun index : Fin (Fintype.card problem.Variable) =>
        let v := numbering.variableIndex.symm index
        { label := (resource.copyLabel v).val
          ports := List.ofFn fun port : Fin (booleanLeftArity problem v) =>
            numbering.wireIndex problem
              (booleanLeftWire problem order v port) }) at hrow
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hrow
    refine ⟨(resource.copyLabel
      (numbering.variableIndex.symm index)).isLt, ?_⟩
    change
      (List.ofFn fun port : Fin (booleanLeftArity problem
        (numbering.variableIndex.symm index)) =>
        numbering.wireIndex problem
          (booleanLeftWire problem order
            (numbering.variableIndex.symm index) port)).length =
      (palette.left.get (resource.copyLabel
        (numbering.variableIndex.symm index))).arity
    rw [List.length_ofFn]
    exact (resource.copyArity
      (numbering.variableIndex.symm index)).symm
  · intro row hrow
    change row ∈ List.ofFn
      (fun index : Fin (Fintype.card problem.Constraint +
        Fintype.card problem.Variable) =>
        let vertex := (numbering.rightVertexIndex problem).symm index
        { label := (resource.rightLabel problem order palette vertex).val
          ports := List.ofFn fun port : Fin (booleanRightArity problem vertex) =>
            numbering.wireIndex problem
              (booleanRightWire problem vertex port) }) at hrow
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hrow
    refine ⟨(resource.rightLabel problem order palette
      ((numbering.rightVertexIndex problem).symm index)).isLt, ?_⟩
    change
      (List.ofFn fun port : Fin (booleanRightArity problem
        ((numbering.rightVertexIndex problem).symm index)) =>
        numbering.wireIndex problem
          (booleanRightWire problem
            ((numbering.rightVertexIndex problem).symm index) port)).length =
      (palette.right.get (resource.rightLabel problem order palette
        ((numbering.rightVertexIndex problem).symm index))).arity
    rw [List.length_ofFn]
    exact (resource.rightArity problem order palette
      ((numbering.rightVertexIndex problem).symm index)).symm

/-- Evaluation of a row whose ordered edge table is `List.ofFn`. -/
private theorem rowValue_ofFn
    {edgeCount arity : ℕ}
    (side : List (SymPlGH.Statement.Signature R 2))
    (label : Fin side.length)
    (ports : Fin arity → Fin edgeCount)
    (hArity : (side.get label).arity = arity)
    (assignment : Fin edgeCount → Fin 2) :
    rowValue side assignment
      { label := label.val, ports := List.ofFn ports } =
    (side.get label).table
      (fun i => assignment (ports (Fin.cast hArity i))) := by
  classical
  simp [rowValue, hArity.symm]

/-- One physical copy row evaluates as the Boolean equality tensor at
that variable, with the public wire numbering. -/
theorem BooleanCSPIncidenceCodeOrder.physical_left_row_value
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (resource : BooleanCSPDirectPaletteResource
      problem order palette)
    (assignment : Fin (Fintype.card (BooleanOccurrencePort problem) +
      Fintype.card problem.Variable) → Fin 2)
    (row : Fin (Fintype.card problem.Variable)) :
    rowValue palette.left assignment
      { label := (resource.copyLabel
          (numbering.variableIndex.symm row)).val
        ports := List.ofFn fun port : Fin (booleanLeftArity problem
          (numbering.variableIndex.symm row)) =>
          numbering.wireIndex problem
            (booleanLeftWire problem order
              (numbering.variableIndex.symm row) port) } =
    booleanLeftSignature problem order
      (numbering.variableIndex.symm row)
      (fun port => assignment (numbering.wireIndex problem
        (booleanLeftWire problem order
          (numbering.variableIndex.symm row) port))) := by
  rw [rowValue_ofFn palette.left
    (resource.copyLabel (numbering.variableIndex.symm row))
    (fun port : Fin (booleanLeftArity problem
      (numbering.variableIndex.symm row)) =>
      numbering.wireIndex problem
        (booleanLeftWire problem order
          (numbering.variableIndex.symm row) port))
    (resource.copyArity (numbering.variableIndex.symm row)) assignment]
  let states : Fin (booleanLeftArity problem
      (numbering.variableIndex.symm row)) → Fin 2 :=
    fun port => assignment (numbering.wireIndex problem
      (booleanLeftWire problem order
        (numbering.variableIndex.symm row) port))
  change (palette.left.get (resource.copyLabel
      (numbering.variableIndex.symm row))).table
      (fun i => states (Fin.cast
        (resource.copyArity (numbering.variableIndex.symm row)) i)) =
    booleanLeftSignature problem order
      (numbering.variableIndex.symm row) states
  exact resource.copyTable (numbering.variableIndex.symm row) states

/-- One physical right row evaluates as its constraint tensor or as
the all-ones marker unary. -/
theorem BooleanCSPIncidenceCodeOrder.physical_right_row_value
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (resource : BooleanCSPDirectPaletteResource
      problem order palette)
    (assignment : Fin (Fintype.card (BooleanOccurrencePort problem) +
      Fintype.card problem.Variable) → Fin 2)
    (row : Fin (Fintype.card problem.Constraint +
      Fintype.card problem.Variable)) :
    rowValue palette.right assignment
      { label := (resource.rightLabel problem order palette
          ((numbering.rightVertexIndex problem).symm row)).val
        ports := List.ofFn fun port : Fin (booleanRightArity problem
          ((numbering.rightVertexIndex problem).symm row)) =>
          numbering.wireIndex problem
            (booleanRightWire problem
              ((numbering.rightVertexIndex problem).symm row) port) } =
    booleanRightSignature problem
      ((numbering.rightVertexIndex problem).symm row)
      (fun port => assignment (numbering.wireIndex problem
        (booleanRightWire problem
          ((numbering.rightVertexIndex problem).symm row) port))) := by
  let vertex := (numbering.rightVertexIndex problem).symm row
  change rowValue palette.right assignment
      { label := (resource.rightLabel problem order palette vertex).val
        ports := List.ofFn fun port : Fin (booleanRightArity problem vertex) =>
          numbering.wireIndex problem
            (booleanRightWire problem vertex port) } = _
  rw [rowValue_ofFn palette.right
    (resource.rightLabel problem order palette vertex)
    (fun port : Fin (booleanRightArity problem vertex) =>
      numbering.wireIndex problem (booleanRightWire problem vertex port))
    (resource.rightArity problem order palette vertex) assignment]
  let states : Fin (booleanRightArity problem vertex) → Fin 2 :=
    fun port => assignment (numbering.wireIndex problem
      (booleanRightWire problem vertex port))
  change (palette.right.get
      (resource.rightLabel problem order palette vertex)).table
      (fun i => states (Fin.cast
        (resource.rightArity problem order palette vertex) i)) =
    booleanRightSignature problem vertex states
  exact resource.rightTable problem order palette vertex states

/-- Actual palette labels and table equations discharge the global
per-assignment public row-match certificate. -/
noncomputable def BooleanCSPIncidenceCodeOrder.physicalRawMatch
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (resource : BooleanCSPDirectPaletteResource
      problem order palette) :
    BooleanCSPRawIncidenceMatch problem order palette
      (numbering.physicalTargetCode problem order palette resource) where
  wireEquiv := (numbering.wireIndex problem).symm
  leftProduct := by
    intro assignment
    change
      ((List.ofFn fun row : Fin (Fintype.card problem.Variable) =>
          let v := numbering.variableIndex.symm row
          { label := (resource.copyLabel v).val
            ports := List.ofFn fun port : Fin (booleanLeftArity problem v) =>
              numbering.wireIndex problem
                (booleanLeftWire problem order v port) }).map
        (rowValue palette.left assignment)).prod =
        ∏ v : problem.Variable,
          booleanLeftSignature problem order v
            (fun port => assignment (numbering.wireIndex problem
              (booleanLeftWire problem order v port)))
    rw [List.map_ofFn, List.prod_ofFn]
    calc
      (∏ row : Fin (Fintype.card problem.Variable),
          rowValue palette.left assignment
            { label := (resource.copyLabel
                (numbering.variableIndex.symm row)).val
              ports := List.ofFn fun port : Fin (booleanLeftArity problem
                (numbering.variableIndex.symm row)) =>
                numbering.wireIndex problem
                  (booleanLeftWire problem order
                    (numbering.variableIndex.symm row) port) }) =
          ∏ row : Fin (Fintype.card problem.Variable),
            booleanLeftSignature problem order
              (numbering.variableIndex.symm row)
              (fun port => assignment (numbering.wireIndex problem
                (booleanLeftWire problem order
                  (numbering.variableIndex.symm row) port))) := by
          apply Finset.prod_congr rfl
          intro row _
          exact numbering.physical_left_row_value
            problem order palette resource assignment row
      _ = _ := by
          apply Fintype.prod_equiv numbering.variableIndex.symm
          intro row
          rfl
  rightProduct := by
    intro assignment
    change
      ((List.ofFn fun row : Fin
          (Fintype.card problem.Constraint + Fintype.card problem.Variable) =>
          let vertex := (numbering.rightVertexIndex problem).symm row
          { label := (resource.rightLabel problem order palette vertex).val
            ports := List.ofFn fun port : Fin
              (booleanRightArity problem vertex) =>
              numbering.wireIndex problem
                (booleanRightWire problem vertex port) }).map
        (rowValue palette.right assignment)).prod =
        ∏ vertex : problem.Constraint ⊕ problem.Variable,
          booleanRightSignature problem vertex
            (fun port => assignment (numbering.wireIndex problem
              (booleanRightWire problem vertex port)))
    rw [List.map_ofFn, List.prod_ofFn]
    calc
      (∏ row : Fin
          (Fintype.card problem.Constraint + Fintype.card problem.Variable),
          rowValue palette.right assignment
            { label := (resource.rightLabel problem order palette
                ((numbering.rightVertexIndex problem).symm row)).val
              ports := List.ofFn fun port : Fin (booleanRightArity problem
                ((numbering.rightVertexIndex problem).symm row)) =>
                numbering.wireIndex problem
                  (booleanRightWire problem
                    ((numbering.rightVertexIndex problem).symm row) port) }) =
          ∏ row : Fin
            (Fintype.card problem.Constraint + Fintype.card problem.Variable),
            booleanRightSignature problem
              ((numbering.rightVertexIndex problem).symm row)
              (fun port => assignment (numbering.wireIndex problem
                (booleanRightWire problem
                  ((numbering.rightVertexIndex problem).symm row) port))) := by
          apply Finset.prod_congr rfl
          intro row _
          exact numbering.physical_right_row_value
            problem order palette resource assignment row
      _ = _ := by
          apply Fintype.prod_equiv
            (numbering.rightVertexIndex problem).symm
          intro row
          rfl

/-- The explicitly constructed physical code has the same exact value
as the Boolean CSP, with no abstract row-match premise. -/
theorem BooleanCSPIncidenceCodeOrder.physical_target_value
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (resource : BooleanCSPDirectPaletteResource
      problem order palette) :
    holant palette
      (numbering.physicalTargetCode problem order palette resource) =
      problem.partitionFunction :=
  (numbering.physicalRawMatch problem order palette resource).holant_eq_partitionFunction
      problem order palette
      (numbering.physicalTargetCode problem order palette resource)

end SymPlGH.Bridge
