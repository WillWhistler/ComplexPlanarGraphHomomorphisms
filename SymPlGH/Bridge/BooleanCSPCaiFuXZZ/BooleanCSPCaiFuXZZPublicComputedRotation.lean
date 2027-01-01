module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWNandPublicCubicCompiler
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZDoublePolygon
public import SymPlGH.Problem.ComputedRotationTableProgram

/-!
# Paid rotation of a public cubic graph

The public graph word contains only ordered edge endpoints. The LR machine
computes its rotation from that word. These equations identify its numeric
successor table with the typed rotation used by the XZZ polygon construction;
no rotation is supplied as part of the source.
-/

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

abbrev xzzLocalNatRow :=
  SymPlGH.listBitEncoding SymPlGH.natBitEncoding

/-- The public graph's actual computed typed rotation rows. -/
def caiFuXZZPublicDirectRows
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    RotationRows
      (input.val.val.toPlanarHomMixedCode.toMultiGraph
        input.val.to_planar_hom_mixed_planar_valid.1) :=
  directRotationRows input.val.val.toPlanarHomMixedCode
    input.val.to_planar_hom_mixed_planar_valid.1
    (decideAligned input.val.val.toPlanarHomMixedCode).2

/-- The paid conversion before proof erasure. -/
def caiFuXZZPublicMixedBaseProgram :
    Program PlaneGraphInput MixedCode
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      MixedCode.encoding.toFinEncoding :=
  SymPlGH.GHStatement.publicMixedCode_fp.toLocalProgram
    MixedCode.encoding.toFinEncoding (by intro _; rfl)

/-- The paid, proof-erased public graph to one-label mixed graph conversion. -/
def caiFuXZZPublicMixedProgram :
    Program CaiFuXZZCubicBipartitePlaneSource MixedCode
      caiFuXZZCubicBipartitePlaneSourceBitEncoding
      MixedCode.encoding.toFinEncoding :=
  caiFuXZZPublicMixedBaseProgram.comp
    (Program.eraseSubtype SymPlGH.GHStatement.publicInputBits.toFinEncoding
    (fun input : PlaneGraphInput =>
      (∀ vertex : Fin input.val.vertices,
        PlanarHom.GraphDegreeMachines.degree
          input.val.toPlanarHomMixedCode vertex.val = 3) ∧
        ∃ side : Fin input.val.vertices → Bool,
          SymPlGH.TwoSorted.IsProperSide input side))

/-- The mixed program computes the mixed code of the input. -/
@[simp] theorem caiFuXZZPublicMixedProgram_run
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    caiFuXZZPublicMixedProgram.run input =
      input.val.val.toPlanarHomMixedCode := rfl

/-- A standard-TM2 program prints the complete numbered LR rotation and
opposite-dart pairing tables directly from a public cubic graph word. -/
def caiFuXZZPublicRotationTablesProgram :
    Program CaiFuXZZCubicBipartitePlaneSource
      (List ℕ × List ℕ)
      caiFuXZZCubicBipartitePlaneSourceBitEncoding
      (SymPlGH.prodBitEncoding xzzLocalNatRow xzzLocalNatRow) :=
  arithmeticTablesProgram.comp caiFuXZZPublicMixedProgram

/-- The rotation tables program computes the arithmetic tables of the mixed code. -/
@[simp] theorem caiFuXZZPublicRotationTablesProgram_run
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    caiFuXZZPublicRotationTablesProgram.run input =
      arithmeticTables input.val.val.toPlanarHomMixedCode := by
  simp only [caiFuXZZPublicRotationTablesProgram,
    Program.comp_run, caiFuXZZPublicMixedProgram_run,
    arithmeticTablesProgram_run]

set_option maxHeartbeats 400000 in
/-- At every numbered source dart, the paid table returns exactly the
successor given by the typed `RotationRows` permutation. -/
theorem caiFuXZZPublicRotationTablesProgram_rotationEntry
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    (caiFuXZZPublicRotationTablesProgram.run input).1 =
      List.ofFn (fun index : Fin (2 * input.val.val.toPlanarHomMixedCode.edges.length) =>
        (PlanarHom.RadialPotts.Assembly.dartIndexEquiv
            input.val.val.toPlanarHomMixedCode.edges.length
            ((caiFuXZZPublicDirectRows input).rotation
              ((PlanarHom.RadialPotts.Assembly.dartIndexEquiv
                input.val.val.toPlanarHomMixedCode.edges.length).symm index))).val) := by
  rw [caiFuXZZPublicRotationTablesProgram_run,
    arithmeticTables_eq_computedNumericTables]
  change List.ofFn (computedNumericRotationEntry
    input.val.val.toPlanarHomMixedCode) = List.ofFn _
  apply congrArg List.ofFn
  funext index
  let g := input.val.val.toPlanarHomMixedCode
  let hg := input.val.to_planar_hom_mixed_planar_valid.1
  let dart := (PlanarHom.RadialPotts.Assembly.dartIndexEquiv g.edges.length).symm index
  have hindex : PlanarHom.RadialPotts.Assembly.dartIndexEquiv g.edges.length dart = index :=
    Equiv.apply_symm_apply _ index
  have hmap := computedRotationMap_rotation_apply g hg dart
  rw [hindex] at hmap
  exact (computedNumericRotationEntry_eq_map g hg index).trans
    (congrArg Fin.val hmap)

/-- Exact remaining geometric obligation for consuming the computed rows
in the public XZZ query. LR acceptance supplies a planar rotation system,
but the current repository has no realization theorem converting its
Fisher doubled-polygon rows into `MultiGraph.Planar`. -/
def CaiFuXZZPublicComputedHostPlanarity : Prop :=
  ∀ input : CaiFuXZZCubicBipartitePlaneSource,
    (caiFuXZZDoublePolygon (caiFuXZZPublicDirectRows input)).Planar

end
end SymPlGH.Bridge
