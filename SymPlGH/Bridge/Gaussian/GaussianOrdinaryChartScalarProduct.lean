module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryVertexPfaffian
public import SymPlGH.Bridge.Gaussian.GaussianOrdinarySparseDataProgram

/-!
# The printed ordinary scalar is the product of public chart scalars

The costed scalar compiler selects one fixed chart packet per public
vertex in left-then-right order. These lists expose those exact
scalars at valid public source positions for the final product proof.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Bridge.ClosedPortTableUniform

variable {P : Presentation 2}

/-- Chart scalars selected at all actual left public vertices. -/
noncomputable def ordinaryLeftChartScalars
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) : List P.K :=
  List.ofFn fun index : Fin input.val.left.length =>
    let row := input.val.left.get index
    let hvalid := input.property.1.1 row
      (List.get_mem input.val.left index)
    (tables.left ⟨row.label, hvalid.1⟩).scalar

/-- Chart scalars selected at all actual right public vertices. -/
noncomputable def ordinaryRightChartScalars
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) : List P.K :=
  List.ofFn fun index : Fin input.val.right.length =>
    let row := input.val.right.get index
    let hvalid := input.property.1.2.1 row
      (List.get_mem input.val.right index)
    (tables.right ⟨row.label, hvalid.1⟩).scalar

/-- The public scalar TM2 output is exactly the product of those
source-order chart scalars, including the empty-side cases. -/
theorem ordinaryScalarProduct_eq_chartScalars
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (planeInputOrdinaryScalarProductProgram tables).run input =
      (ordinaryLeftChartScalars tables input).prod *
        (ordinaryRightChartScalars tables input).prod := by
  rw [planeInputOrdinaryScalarProductProgram_run,
    rawCodeOrdinaryScalarProductProgram_run,
    rawCodeOrdinaryLocalPacketsProgram_run,
    List.map_append, List.prod_append]
  congr 1
  · unfold ordinaryLeftChartScalars
    apply congrArg List.prod
    apply List.ext_getElem
    · simp
    intro index hleft hright
    simp only [List.getElem_map, List.getElem_ofFn]
    have hindex : index < input.val.left.length := by
      simpa using hleft
    let row := input.val.left[index]'hindex
    have hlabel :=
      (input.property.1.1 row (List.getElem_mem hindex)).1
    simpa [row, flattenRow,
      ordinaryLocalBorderedPacket,
      List.get_eq_getElem] using
      congrArg (fun packet : OrdinaryLocalBorderedPacket P =>
        packet.2.1)
        (fixedOrdinaryLocalPackets_left_get tables
          ⟨row.label, hlabel⟩)
  · unfold ordinaryRightChartScalars
    apply congrArg List.prod
    apply List.ext_getElem
    · simp
    intro index hleft hright
    simp only [List.getElem_map, List.getElem_ofFn]
    have hindex : index < input.val.right.length := by
      simpa using hleft
    let row := input.val.right[index]'hindex
    have hlabel :=
      (input.property.1.2.1 row (List.getElem_mem hindex)).1
    simpa [row, flattenRow,
      ordinaryLocalBorderedPacket,
      List.get_eq_getElem] using
      congrArg (fun packet : OrdinaryLocalBorderedPacket P =>
        packet.2.1)
        (fixedOrdinaryLocalPackets_right_get tables
          ⟨row.label, hlabel⟩)

end SymPlGH.Bridge.Gaussian
