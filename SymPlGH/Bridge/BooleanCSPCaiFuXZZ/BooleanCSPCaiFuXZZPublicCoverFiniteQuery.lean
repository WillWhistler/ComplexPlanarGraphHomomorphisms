module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZComputedHostPlanar
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZGeneralPublicPaidReadout
public import SymPlGH.Bridge.PlanarHomFieldAnswerReverse
public import SymPlGH.Statement.RationalScalarProgram
public import PlanarHom.LocalRationalRecode

/-!
# From planar covers to cubic bipartite planar covers

Delete isolates, print the certified Fig. 3 query grid, and apply the
physical rational readout to its complete answer list. The isolate
factor is recovered in the fixed rational field. The source graph may
itself have any degrees and need not be bipartite.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Bridge

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.Problem.GraphMatrix
open SymPlGH.Bridge.PlanarHomFieldAnswerReverse

noncomputable abbrev Source_booleanCSPCaiFuXZZPublicCoverFiniteQuery := publicInputBits.toFinEncoding
noncomputable abbrev BooleanCSPCaiFuXZZPublicCoverFiniteQuery.CubicBits := caiFuXZZCubicBipartitePlaneSourceBitEncoding
open BooleanCSPCaiFuXZZPublicCoverFiniteQuery
noncomputable abbrev FieldCode := numberFieldEncoding rationalExactField.planarHomBasis
noncomputable abbrev FieldBits_booleanCSPCaiFuXZZPublicCoverFiniteQuery := FieldCode.toFinEncoding
noncomputable abbrev P_booleanCSPCaiFuXZZPublicCoverFiniteQuery := caiFuGWNandSinglePresentation
noncomputable abbrev CubicAnswer := valueBitEncoding P_booleanCSPCaiFuXZZPublicCoverFiniteQuery
noncomputable abbrev CubicAnswers := listBitEncoding CubicAnswer
abbrev BooleanCSPCaiFuXZZPublicCoverFiniteQuery.Triple := (BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)).toFinEncoding

theorem rationalBasis_coordinate (x : ℚ)
    (i : Fin rationalExactField.dimension) :
    rationalExactField.planarHomBasis.equivFun x i = x := by
  rw [rationalExactField.planarHomBasis_coordinates]
  change PlanarHom.ProperColoringPottsReduction.rationalBasis.equivFun x i = x
  simp [PlanarHom.ProperColoringPottsReduction.rationalBasis, Module.Basis.equivFun_apply,
    Module.Basis.singleton_repr]

def fieldToLocalRat : Program rationalExactField.K ℚ FieldBits_booleanCSPCaiFuXZZPublicCoverFiniteQuery ratBitEncoding := by
  let i : Fin rationalExactField.dimension := ⟨0, by decide⟩
  have h : FP FieldCode BitEncoding.rat id :=
    (PlanarHom.FixedFieldArithmetic.fp_coordinate rationalExactField.planarHomBasis i).congr
      (fun x => rationalBasis_coordinate x i)
  exact (h.comp PlanarHom.LocalRationalRecode.fp_recode).toLocalProgram
    ratBitEncoding (by intro _; rfl)

def localRatToField : Program ℚ rationalExactField.K ratBitEncoding FieldBits_booleanCSPCaiFuXZZPublicCoverFiniteQuery := by
  have h : FP (BitEncoding.ofLocal ratBitEncoding) FieldCode id := by
    apply PlanarHom.FixedFieldArithmetic.fp_of_coordinates
    intro i
    exact local_rational_to_source_fp.congr (fun x => (rationalBasis_coordinate x i).symm)
  exact h.toLocalProgram FieldBits_booleanCSPCaiFuXZZPublicCoverFiniteQuery (by intro _; rfl)

def cubicAnswerToLocalRat : Program P_booleanCSPCaiFuXZZPublicCoverFiniteQuery.K ℚ CubicAnswer ratBitEncoding :=
  fieldToLocalRat.comp (Program.ofPolytime _ _ id
    (challenge_answer_to_source_polytime P_booleanCSPCaiFuXZZPublicCoverFiniteQuery rationalExactField.planarHomBasis
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ)))

private theorem localRatToField_run (x : ℚ) : localRatToField.run x = x := rfl

/-- The exact public Fig. 3 cubic bipartite query list. All cap counts
are paid for by the edge frames of the printed active graph. -/
def caiFuXZZPublicCoverCubicQueryProgram :
    Program PlaneGraphInput (List CaiFuXZZCubicBipartitePlaneSource)
      Source_booleanCSPCaiFuXZZPublicCoverFiniteQuery (listBitEncoding CubicBits) :=
  (caiFuXZZGeneralPublicPaidTypedGridProgram
    cai_fu_xzz_general_public_computed_host_planarity).comp publicPrintedActivePlaneInputProgram

/-- The cubic cover query program computes the typed grid of queries. -/
@[simp] theorem caiFuXZZPublicCoverCubicQueryProgram_run (input : PlaneGraphInput) :
    caiFuXZZPublicCoverCubicQueryProgram.run input =
      (caiFuXZZGeneralPublicPaidTypedGridProgram
        cai_fu_xzz_general_public_computed_host_planarity).run
          (publicPrintedActivePlaneInputProgram.run input) := by
  simp only [caiFuXZZPublicCoverCubicQueryProgram, Program.comp_run]

def publicCoverCubicRecoveryProgram :
    Program (PlaneGraphInput × List P_booleanCSPCaiFuXZZPublicCoverFiniteQuery.K) rationalExactField.K
      (prodBitEncoding Source_booleanCSPCaiFuXZZPublicCoverFiniteQuery CubicAnswers) FieldBits_booleanCSPCaiFuXZZPublicCoverFiniteQuery := by
  let source := projectFirst Source_booleanCSPCaiFuXZZPublicCoverFiniteQuery CubicAnswers
  let answers := (mapFramedList cubicAnswerToLocalRat).comp (projectSecond Source_booleanCSPCaiFuXZZPublicCoverFiniteQuery CubicAnswers)
  let active := publicPrintedActivePlaneInputProgram.comp source
  let edges := xzzGeneralPublicEdgeFramesProgram.comp active
  let read := (xzzSourcePaidPhysicalReadoutProgram Triple).comp (edges.fanout answers)
  exact (twinNumericRecoveryProgram rationalExactField 2).comp
    (source.fanout (localRatToField.comp read))

theorem publicCoverCubicRecoveryProgram_run (input : PlaneGraphInput) (answers : List P_booleanCSPCaiFuXZZPublicCoverFiniteQuery.K) :
    publicCoverCubicRecoveryProgram.run (input, answers) =
      (2 : ℚ) ^ publicActiveIsolateCountProgram.run input *
        (xzzSourcePaidPhysicalReadoutProgram Triple).run
          ((publicPrintedActivePlaneInputProgram.run input).val.toPlanarHomMixedCode.edges,
            answers) := by
  unfold publicCoverCubicRecoveryProgram
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, xzzGeneralPublicEdgeFramesProgram_run, localRatToField_run]
  have hal : answers.map cubicAnswerToLocalRat.run = (answers : List ℚ) := by
    change List.map (id : ℚ → ℚ) (answers : List ℚ) = answers
    exact List.map_id _
  rw [hal]
  exact twinNumericRecoveryProgram_run rationalExactField 2 input _

/-- An exact standard TM2 finite query from the public plane-graph
cover problem to the public cubic bipartite plane-graph cover problem. -/
def caiFuXZZPublicCoverCubicFiniteQuery :
    StructuredFiniteQuery Source_booleanCSPCaiFuXZZPublicCoverFiniteQuery CubicBits FieldBits_booleanCSPCaiFuXZZPublicCoverFiniteQuery CubicAnswer
      caiFuXZZGeneralPublicCoverValue caiFuXZZPublicVertexCoverValue where
  queries := caiFuXZZPublicCoverCubicQueryProgram.run
  recover input answers := publicCoverCubicRecoveryProgram.run (input, answers)
  correct input := by
    let active := publicPrintedActivePlaneInputProgram.run input
    have hi := caiFuXZZ_publicMixed_incident active
      (publicPrintedActivePlaneInputProgram_noIsolates input)
    rw [publicCoverCubicRecoveryProgram_run, caiFuXZZPublicCoverCubicQueryProgram_run]
    rw [caiFuXZZGeneralPublicPaidTypedGridProgram_coverValue _ active hi]
    exact (caiFuXZZGeneralPublicCoverValue_active input).symm
  queryProgram := caiFuXZZPublicCoverCubicQueryProgram
  recoveryProgram := publicCoverCubicRecoveryProgram
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

end SymPlGH.Bridge
