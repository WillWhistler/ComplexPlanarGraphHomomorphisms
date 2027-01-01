module

public import SymPlGH.Problem.SplitGridIsingChart
public import SymPlGH.Problem.Ising.IsingSiteQueryCompiler
public import SymPlGH.Bridge.PlanarHomFieldAnswerReverse
public import SymPlGH.Bridge.PlanarHomFieldAnswerRecode
public import SymPlGH.Statement.FieldListProductProgram
public import PlanarHom.SourceListRecode

/-!
# Exact evaluation of a grid in Ising form

The fixed shore tables print the scalar and spin insertion rows from
the actual degrees. The Ising evaluator reads the numbered
plane graph and each insertion mask.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.GridIsingChart

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open scoped BigOperators

variable {layers : ℕ} {L R : Type}
variable {F : ExactFieldPresentation} {D : SplitPeriodicTables layers L R F.K}
variable (C : GridIsingChart F D)

abbrev SplitGridIsingEvaluator.FieldBits (F : ExactFieldPresentation) : SymPlGH.BitEncoding F.K :=
  F.toValueCodecPresentation.bitEncoding
open SplitGridIsingEvaluator

abbrev SplitGridIsingEvaluator.InputBits := BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits

private def scalarProductProgram :
    Program PlaneInput F.K SymPlGH.TwoSorted.publicInputBits (FieldBits F) :=
  let P := F.toValueCodecPresentation
  let read := splitResidueValuesProgram C.left C.right (FieldBits F) C.leftScalar C.rightScalar
  P.multiplicationProgram.comp ((P.fieldListProduct.parallel P.fieldListProduct).comp read)

set_option backward.isDefEq.respectTransparency false in
private theorem scalarProductProgram_run (input : PlaneInput) :
    C.scalarProductProgram.run input = ∏ v, C.vertexScalar input 1 v := by
  simp only [scalarProductProgram, Program.comp_run, Program.parallel_run,
    SymPlGH.Statement.Presentation.fieldListProduct_run,
    SymPlGH.Statement.Presentation.multiplicationProgram_run,
    splitResidueValuesProgram_run, List.prod_ofFn, vertexScalar, input.prod_joinVertexFunction,
    Nat.one_mul]

/-- The sites list the split insertion sites. -/
theorem ofFn_sites (input : PlaneInput) (layer : Fin layers) :
    List.ofFn (C.sites input 1 layer) = splitInsertionSites C.left C.right input layer := by
  unfold sites
  simp only [Nat.one_mul, input.ofFn_joinVertexFunction, splitInsertionSites]

private theorem fp_layerSites (layer : Fin layers) :
    FP InputBits BitEncoding.bool.list (fun input => List.ofFn (C.sites input 1 layer)) := by
  let localSites := BitEncoding.ofLocal (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding)
  have hrecode : FP localSites BitEncoding.bool.list (id : List Bool → List Bool) := by
    have h := PlanarHom.SourceListRecode.fp_recode BitEncoding.bool
    exact h.transportInput (ea := localSites) id (fun xs => by
      change (SymPlGH.listBitEncoding BitEncoding.bool.toFinEncoding).encode xs =
        (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding).encode xs
      simpa only [List.map_id] using
        (SymPlGH.listBitEncoding_encode_map_of_encode_eq BitEncoding.bool.toFinEncoding
          SymPlGH.boolBitEncoding id (by intro _; rfl) xs).symm)
  have h := (FP.ofLocalProgram (splitSiteListProgram C.left C.right layer)).comp hrecode
  exact h.congr (fun input => by
    simp only [Function.comp_apply, id_eq, splitSiteListProgram_run, C.ofFn_sites])

variable [Fintype L] [Fintype R]

include C in
/-- The grid in Ising form has an exact evaluator on every two-shore
plane input, with no nonvanishing promise. -/
theorem fp_gridValue :
    FP InputBits (numberFieldEncoding F.planarHomBasis) (SplitPeriodicTables.gridValue F D) := by
  have hscalar : FP InputBits (numberFieldEncoding F.planarHomBasis)
      (fun input => ∏ v, C.vertexScalar input 1 v) :=
    ((FP.ofLocalProgram C.scalarProductProgram).comp
      (SymPlGH.Bridge.PlanarHomFieldAnswerReverse.presentation_to_source_basis_fp
        F.toValueCodecPresentation F.planarHomBasis (LinearMap.id : F.K →ₗ[ℚ] F.K))).congr
        (fun input => C.scalarProductProgram_run input)
  have hgraph : FP InputBits SymPlGH.GHStatement.publicInputBits PlaneInput.toOrdinaryInput :=
    PlaneInput.toOrdinaryBitized_polytime
  have heval := SymPlGH.GHStatement.fp_layeredIsingSum_of_clients InputBits F layers
    PlaneInput.toOrdinaryInput C.weights (fun input => C.vertexScalar input 1)
    (fun input => C.sites input 1) hscalar (fun layer =>
      SymPlGH.GHStatement.fp_requestedSpinIsingValue_of_siteWriters InputBits F (C.weights layer)
        PlaneInput.toOrdinaryInput (fun input => C.sites input 1 layer)
        (hgraph.comp SymPlGH.GHStatement.fp_publicPlanarHomGraphCode) (C.fp_layerSites layer))
  exact heval.congr (fun input => (C.gridValue_eq_layered input).symm)

/-- The same evaluator with the exact coordinate encoding used by
field-valued recovery programs. -/
def gridEvaluatorProgram :
    Program PlaneInput F.K SymPlGH.TwoSorted.publicInputBits (FieldBits F) :=
  (C.fp_gridValue.comp
    (SymPlGH.Bridge.PlanarHomFieldAnswerRecode.source_to_presentation_bits
      F.planarHomBasis F.toValueCodecPresentation (LinearMap.id : F.K →ₗ[ℚ] F.K))).toLocalProgram
    (FieldBits F) (fun _ => rfl)

/-- Running `C.gridEvaluatorProgram` on `input` returns `SplitPeriodicTables.gridValue F D input`. -/
@[simp] theorem gridEvaluatorProgram_run (input : PlaneInput) :
    C.gridEvaluatorProgram.run input = SplitPeriodicTables.gridValue F D input := rfl

end SymPlGH.TwoSorted.GridIsingChart
