module

public import SymPlGH.Problem.Ising.IsingSpinSiteBoundaryBridge
public import PlanarHom.SourceListRecode
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# Costed solver and Ising evaluator for requested spin sites

The source graph and one Boolean per vertex are encoded together. The
Boolean Gaussian solver supplies an edge mask when one exists. The
two-label FKT machine evaluates the resulting signed-edge problem.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open PairProjectionMachines

local instance (K : Type) : DecidableEq K := Classical.decEq K

abbrev sourceSitesInput :=
  PlanarHom.Complexity.GraphCode.encoding.prod BitEncoding.bool.list

private abbrev localBoolList :=
  SymPlGH.listBitEncoding SymPlGH.boolBitEncoding

private abbrev localSolverOption :=
  SymPlGH.optionBitEncoding localBoolList

/-- Total encoded computation. The value on nonplanar or malformed
inputs is simply an extension of the promised Ising evaluator. -/
def requestedSpinIsingProgramValue
    (field : ExactFieldPresentation) (weight : field.K)
    (input : PlanarHom.Complexity.GraphCode × List Bool) : field.K :=
  match graphSpinSitesSolver input with
  | none => 0
  | some mask =>
      PlanarHom.MaterializedPolynomialInterpolationMachines.recover
        (-weight)
        (isingTwoLabelOuterTable field weight
          (twoLabelFromMaskCode (input.1, mask)))

/-- The total requested-site computation has a standard polynomial-time
TM2 program from the actual graph and site-list words. -/
theorem fp_requestedSpinIsingProgramValue
    (field : ExactFieldPresentation) (weight : field.K) :
    FP sourceSitesInput
      (numberFieldEncoding field.planarHomBasis)
      (requestedSpinIsingProgramValue field weight) := by
  let solverCode := BitEncoding.ofLocal localSolverOption
  let localListCode := BitEncoding.ofLocal localBoolList
  have hsolver : FP sourceSitesInput solverCode
      graphSpinSitesSolver := fp_graphSpinSitesSolver
  have hsome : FP sourceSitesInput BitEncoding.bool
      (fun input => (graphSpinSitesSolver input).isSome) := by
    have hlocal : FP solverCode BitEncoding.bool
        Option.isSome :=
      (FP.ofLocalProgram (optionIsSome localBoolList)).transportOutput
        (fun _ => rfl)
    exact hsolver.comp hlocal
  have hdefault : FP sourceSitesInput localListCode
      (fun input => (graphSpinSitesSolver input).getD []) := by
    have hlocal : FP solverCode localListCode
        (fun option : Option (List Bool) => option.getD []) :=
      FP.ofLocalProgram (optionGetD localBoolList [])
    exact hsolver.comp hlocal
  have hrecode : FP localListCode BitEncoding.bool.list
      (id : List Bool → List Bool) := by
    have h := PlanarHom.SourceListRecode.fp_recode BitEncoding.bool
    exact h.transportInput
      (ea := localListCode) id (fun xs => by
        change (SymPlGH.listBitEncoding
            BitEncoding.bool.toFinEncoding).encode xs =
          (SymPlGH.listBitEncoding
            SymPlGH.boolBitEncoding).encode xs
        simpa only [List.map_id] using
          (SymPlGH.listBitEncoding_encode_map_of_encode_eq
          BitEncoding.bool.toFinEncoding SymPlGH.boolBitEncoding id
          (by intro value; rfl) xs).symm)
  have hmask : FP sourceSitesInput BitEncoding.bool.list
      (fun input => (graphSpinSitesSolver input).getD []) := by
    simpa only [Function.comp_def, id_eq] using hdefault.comp hrecode
  have hgraph : FP sourceSitesInput
      PlanarHom.Complexity.GraphCode.encoding Prod.fst :=
    fp_fst _ _
  have hmasked : FP sourceSitesInput
      (PlanarHom.Complexity.GraphCode.encoding.prod
        BitEncoding.bool.list)
      (fun input => (input.1,
        (graphSpinSitesSolver input).getD [])) :=
    hgraph.pair hmask
  have hvalue : FP sourceSitesInput
      (numberFieldEncoding field.planarHomBasis)
      (fun input =>
        PlanarHom.MaterializedPolynomialInterpolationMachines.recover
          (-weight)
          (isingTwoLabelOuterTable field weight
            (twoLabelFromMaskCode
              (input.1, (graphSpinSitesSolver input).getD [])))) :=
    (hmasked.comp fp_twoLabelFromMaskCode).comp
      (fp_isingTwoLabelRecover field weight (-weight))
  have hzero : FP sourceSitesInput
      (numberFieldEncoding field.planarHomBasis)
      (fun _ => (0 : field.K)) := fp_const _ _ 0
  have htest : FP sourceSitesInput BitEncoding.bool
      (fun input => decide
        ((graphSpinSitesSolver input).isSome = true)) := by
    apply hsome.congr
    intro input
    cases graphSpinSitesSolver input <;> rfl
  have hbranch := htest.ite hvalue hzero
  apply hbranch.congr
  intro input
  unfold requestedSpinIsingProgramValue
  cases graphSpinSitesSolver input <;> simp

end SymPlGH.GHStatement
