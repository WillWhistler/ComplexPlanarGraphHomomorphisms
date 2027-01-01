module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPublicComputedRotation
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZDoublePolygonNumericExact

/-! The source-paid LR rotation table for an arbitrary public planar
graph. The XZZ input graph need not be cubic; its doubled polygon is. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Medial
open PlanarHom.Complexity
open PlanarHom.PlanarityLRRealization
open PlanarHom.PlanarityLRConstraints
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

abbrev xzzNatRow :=
  SymPlGH.listBitEncoding SymPlGH.natBitEncoding

/-- The source graph's actual computed typed rotation rows, with no
degree restriction on the original vertices. -/
def caiFuXZZGeneralPublicDirectRows (input : PlaneGraphInput) :
    RotationRows
      (input.val.toPlanarHomMixedCode.toMultiGraph
        input.to_planar_hom_mixed_planar_valid.1) :=
  directRotationRows input.val.toPlanarHomMixedCode
    input.to_planar_hom_mixed_planar_valid.1
    (decideAligned input.val.toPlanarHomMixedCode).2

/-- Print the complete LR successor and opposite-dart tables from any
endpoint-only public plane word. -/
def caiFuXZZGeneralPublicRotationTablesProgram :
    Program PlaneGraphInput (List ℕ × List ℕ)
      publicInputBits.toFinEncoding
      (SymPlGH.prodBitEncoding xzzNatRow xzzNatRow) := by
  let base : Program PlaneGraphInput MixedCode
      publicInputBits.toFinEncoding
      MixedCode.encoding.toFinEncoding :=
    publicMixedCode_fp.toLocalProgram
      MixedCode.encoding.toFinEncoding (by intro _; rfl)
  exact arithmeticTablesProgram.comp base

/-- The rotation tables program computes the arithmetic tables of the mixed code. -/
@[simp] theorem caiFuXZZGeneralPublicRotationTablesProgram_run
    (input : PlaneGraphInput) :
    caiFuXZZGeneralPublicRotationTablesProgram.run input =
      arithmeticTables input.val.toPlanarHomMixedCode := by
  simp [caiFuXZZGeneralPublicRotationTablesProgram,
    FP.toLocalProgram, Program.ofPolytime]

set_option maxHeartbeats 400000 in
/-- At each numbered dart, the paid general-source table is the
successor of the typed LR rotation. Parallel occurrences remain
distinct through `dartIndexEquiv`. -/
theorem caiFuXZZGeneralPublicRotationTablesProgram_rotationEntry
    (input : PlaneGraphInput) :
    (caiFuXZZGeneralPublicRotationTablesProgram.run input).1 =
      xzzTypedRotationTable (caiFuXZZGeneralPublicDirectRows input) := by
  rw [caiFuXZZGeneralPublicRotationTablesProgram_run,
    arithmeticTables_eq_computedNumericTables]
  change List.ofFn (computedNumericRotationEntry
    input.val.toPlanarHomMixedCode) = List.ofFn _
  apply congrArg List.ofFn
  funext index
  let g := input.val.toPlanarHomMixedCode
  let hg := input.to_planar_hom_mixed_planar_valid.1
  let dart := (PlanarHom.RadialPotts.Assembly.dartIndexEquiv g.edges.length).symm index
  have hindex : PlanarHom.RadialPotts.Assembly.dartIndexEquiv g.edges.length dart = index :=
    Equiv.apply_symm_apply _ index
  have hmap := computedRotationMap_rotation_apply g hg dart
  rw [hindex] at hmap
  exact (computedNumericRotationEntry_eq_map g hg index).trans
    (congrArg Fin.val hmap)

end
end SymPlGH.Bridge
