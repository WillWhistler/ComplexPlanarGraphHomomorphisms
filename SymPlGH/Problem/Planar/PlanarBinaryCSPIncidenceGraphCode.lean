module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPNumericGraph
public import SymPlGH.Core.GaussianFiniteSigmaWord

/-!
# Ordered public incidence graphs for binary planar CSP

Variable vertices precede constraint vertices. The ordered edge row
scans each constraint's scope from first slot to last, keeping repeated
variables and repeated constraint occurrences.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

/-- Each scope frame contributes one edge ending at its numbered
constraint vertex. -/
def RawInstance.numericIncidenceGraphCode (code : RawInstance) : PlanarCounting.Statement.GraphCode where
  vertices := code.variableCount + code.constraints.length
  edges := (code.constraints.mapIdx fun i record =>
    record.scope.map fun v => (v,code.variableCount + i)).flatten

end SymPlGH.Problem.CSP

namespace BinaryPlanarCSP.Statement

open PlanarCounting.Statement
open scoped BigOperators

abbrev scopeWidth (code : RawCode) (c : Fin code.constraints.length) :=
  (code.constraints.get c).args.length

abbrev PlanarBinaryCSPIncidenceGraphCode.slotCount (code : RawCode) := ∑ c : Fin code.constraints.length, scopeWidth code c
open PlanarBinaryCSPIncidenceGraphCode

def slotEndpoints (code : RawCode) (edge : IncidenceEdge code) : ℕ × ℕ :=
  (((code.constraints.get edge.1).args.get edge.2).val,code.variableCount + edge.1.val)

/-- The occurrence code for the full incidence graph, in source
constraint order and then scope-slot order. -/
def RawCode.incidenceGraphCode (code : RawCode) : GraphCode where
  vertices := code.variableCount + code.constraints.length
  edges := List.ofFn fun e : Fin (slotCount code) => slotEndpoints code (finSigmaFinEquiv.symm e)

/-- The incidence graph has one vertex per variable and one per constraint. -/
@[simp] theorem RawCode.incidenceGraphCode_vertices (code : RawCode) :
    code.incidenceGraphCode.vertices = code.variableCount + code.constraints.length := rfl

/-- The incidence graph has one edge per argument position of each constraint. -/
@[simp] theorem RawCode.incidenceGraphCode_edges_length (code : RawCode) :
    code.incidenceGraphCode.edges.length = ∑ c : Fin code.constraints.length, (code.constraints.get c).args.length :=
  List.length_ofFn

/-- The first block contains every variable, including isolated ones.
The second block contains one vertex for each constraint occurrence. -/
def RawCode.incidenceVertexEquiv (code : RawCode) :
    (Fin code.variableCount ⊕ Fin code.constraints.length) ≃ Fin code.incidenceGraphCode.vertices :=
  finSumFinEquiv

/-- A variable vertex keeps its index. -/
@[simp] theorem RawCode.incidenceVertexEquiv_variable (code : RawCode) (v : Fin code.variableCount) :
    (code.incidenceVertexEquiv (.inl v)).val = v.val := rfl

/-- The vertex of constraint `c` has index the variable count plus `c`. -/
@[simp] theorem RawCode.incidenceVertexEquiv_constraint (code : RawCode) (c : Fin code.constraints.length) :
    (code.incidenceVertexEquiv (.inr c)).val = code.variableCount + c.val := rfl

/-- A printed index identifies a particular scope slot even when two
edges have the same endpoints. -/
def RawCode.incidenceEdgeIndexEquiv (code : RawCode) :
    Fin code.incidenceGraphCode.edges.length ≃ IncidenceEdge code :=
  (finCongr code.incidenceGraphCode_edges_length).trans finSigmaFinEquiv.symm

/-- Each incidence edge joins the variable at an argument slot to the vertex of its constraint. -/
theorem RawCode.incidenceGraphCode_get (code : RawCode) (e : Fin code.incidenceGraphCode.edges.length) :
    let slot := code.incidenceEdgeIndexEquiv e
    code.incidenceGraphCode.edges.get e =
      (((code.constraints.get slot.1).args.get slot.2).val,code.variableCount + slot.1.val) := by
  let row := List.ofFn (fun i : Fin (slotCount code) => slotEndpoints code (finSigmaFinEquiv.symm i))
  let position : Fin row.length := ⟨e.val,e.isLt⟩
  change row.get position = slotEndpoints code (code.incidenceEdgeIndexEquiv e)
  change (List.ofFn _).get position = _
  rw [List.get_ofFn]
  rfl

/-- The incidence graph code is valid. -/
theorem RawCode.incidenceGraphCode_valid (code : RawCode) : code.incidenceGraphCode.Valid := by
  intro e
  rw [code.incidenceGraphCode_get]
  let slot := code.incidenceEdgeIndexEquiv e
  exact ⟨((code.constraints.get slot.1).args.get slot.2).isLt.trans_le (Nat.le_add_right _ _),
    Nat.add_lt_add_left slot.1.isLt _⟩

/-- The code represents exactly the original incidence occurrences
under the block numbering of vertices and the slot numbering of edges. -/
theorem RawCode.incidenceGraphCode_toGraph (code : RawCode) :
    code.incidenceGraphCode.toGraph code.incidenceGraphCode_valid =
      code.incidenceGraph.relabel code.incidenceVertexEquiv code.incidenceEdgeIndexEquiv.symm := by
  unfold GraphCode.toGraph MultiGraph.relabel
  congr 1 <;> funext e <;> apply Fin.ext
  · change (code.incidenceGraphCode.edges.get e).1 = _
    rw [code.incidenceGraphCode_get]
    rfl
  · change (code.incidenceGraphCode.edges.get e).2 = _
    rw [code.incidenceGraphCode_get]
    rfl

/-- The incidence graph of a plane CSP code is plane. -/
theorem RawCode.incidenceGraphCode_isPlane (code : RawCode) (hplane : code.IsPlane) :
    (code.incidenceGraphCode.toGraph code.incidenceGraphCode_valid).IsPlane := by
  rw [code.incidenceGraphCode_toGraph]
  exact hplane.relabel code.incidenceVertexEquiv code.incidenceEdgeIndexEquiv.symm

/-- The public plane graph input of the incidence graph of a plane code. -/
def RawCode.incidencePlaneGraphInput (code : RawCode) (hplane : code.IsPlane) : PlaneGraphInput :=
  ⟨code.incidenceGraphCode,⟨code.incidenceGraphCode_valid,code.incidenceGraphCode_isPlane hplane⟩⟩

/-- The public derived graph is available on the original plane promise. -/
def PlaneInput.incidenceGraphInput {d : ℕ} {P : Presentation d} (input : PlaneInput P) : PlaneGraphInput :=
  input.val.incidencePlaneGraphInput input.property.2

/-- The dimension-free numeric expansion prints the same ordered row
as the finite-sigma incidence numbering. -/
theorem RawCode.toNumeric_incidenceGraphCode (code : RawCode) :
    code.toNumeric.numericIncidenceGraphCode = code.incidenceGraphCode := by
  unfold SymPlGH.Problem.CSP.RawInstance.numericIncidenceGraphCode RawCode.incidenceGraphCode RawCode.toNumeric
  congr 1
  · rw [List.length_map]
  · rw [SymPlGH.Core.Gaussian.ofFn_finSigmaFinEquiv_symm_eq_flatten (scopeWidth code) (slotEndpoints code)]
    rw [List.mapIdx_eq_ofFn,List.ofFn_congr (List.length_map ConstraintOccurrence.toNumeric)]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext c
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast,ConstraintOccurrence.toNumeric,
      List.map_map,slotEndpoints]
    conv_lhs =>
      rw [← List.ofFn_get code.constraints[c.val].args,List.map_ofFn]
    rfl

end BinaryPlanarCSP.Statement
