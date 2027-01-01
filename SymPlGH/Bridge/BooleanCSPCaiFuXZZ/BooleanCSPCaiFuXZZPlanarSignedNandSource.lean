module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPlanarSignedNandLeaves
public import SymPlGH.Problem.Source.SourcePendantUnaryBatch
public import PlanarHom.SignedNandNumericSemantics
public import PlanarHom.SignedNandPlanarHardness
public import PlanarHom.MixedColorReindex

/-!
# Public plane graph underlying a signed NAND source

Erase the unary `[1,-1]` rows of a planar signed NAND mixed code, and
retain their ordered vertex occurrences as marks. The public graph
round-trip preserves every binary edge, loop and isolate.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option backward.isDefEq.respectTransparency false

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.FixedGadgetNetwork
open scoped BigOperators

noncomputable section

/-- The public plane graph underlying a signed NAND source. -/
def xzzSignedNandPlainInput
    (source : {g : MixedCode // g.PlanarValid 1 1}) : PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomMixedInput
    ⟨PlanarHom.HomogeneousSourceOrientation.eraseDomains source.val,
      eraseDomains_planarValid source.val source.property⟩

/-- The mixed code of the plain input of a signed NAND source is the source with its domains
    erased. -/
theorem xzzSignedNandPlainInput_roundtrip
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    (xzzSignedNandPlainInput source).val.toPlanarHomMixedCode =
      PlanarHom.HomogeneousSourceOrientation.eraseDomains source.val :=
  PlaneGraphInput.ofPlanarHomMixedInput_roundtrip _

/-- The marked vertices of a signed NAND source. -/
def xzzSignedNandMarks
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    List (Fin (xzzSignedNandPlainInput source).val.vertices) :=
  source.val.unaries.attach.map fun entry =>
    ⟨entry.1.1, (source.property.1.2 entry.1 entry.2).1⟩

private theorem xzzSignedNandMarks_prod
    (source : {g : MixedCode // g.PlanarValid 1 1})
    (σ : Fin source.val.vertices → Fin 2) :
    ((xzzSignedNandMarks source).map fun mark =>
      if σ mark = 0 then (1 : ℚ) else -1).prod =
      (source.val.unaries.map
        (MixedCode.unaryValue source.val.vertices 1
          (fun _ bit => if bit = (0 : Fin 2) then (1 : ℚ) else -1) σ)).prod := by
  unfold xzzSignedNandMarks
  have hright :
      source.val.unaries.map
          (MixedCode.unaryValue source.val.vertices 1
            (fun _ bit => if bit = (0 : Fin 2) then (1 : ℚ) else -1) σ) =
        source.val.unaries.attach.map fun entry =>
          MixedCode.unaryValue source.val.vertices 1
            (fun _ bit => if bit = (0 : Fin 2) then (1 : ℚ) else -1)
            σ entry.1 := by
    simpa only [List.map_map, Function.comp_def] using
      (congrArg (List.map (MixedCode.unaryValue source.val.vertices 1
        (fun _ bit => if bit = (0 : Fin 2) then (1 : ℚ) else -1) σ))
        (List.attach_map_subtype_val source.val.unaries)).symm
  rw [hright]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro entry _
  have hv := source.property.1.2 entry.1 entry.2
  simp only [MixedCode.unaryValue, dite_eq_left hv]
  congr 1

/-- The signed marked value of the plain input is the value of the source. -/
theorem xzzSignedNandPlainInput_signedValue
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    xzzSignedMarkedValue
        (xzzSignedNandPlainInput source)
        (xzzSignedNandMarks source) =
      source.val.evaluate source.property.1
        (fun _ first second =>
          (SymPlGH.Problem.GraphMatrix.independentSetNAND first second : ℚ))
        (fun _ bit => if bit = (0 : Fin 2) then (1 : ℚ) else -1)
        (fun _ => 1) := by
  have hedges :
      (xzzSignedNandPlainInput source).val.toPlanarHomMixedCode.edges =
        source.val.edges := by
    have h := congrArg MixedCode.edges
      (xzzSignedNandPlainInput_roundtrip source)
    simpa only [PlanarHom.HomogeneousSourceOrientation.eraseDomains_edges]
      using h
  have hunaries :
      (xzzSignedNandPlainInput source).val.toPlanarHomMixedCode.unaries =
        [] := by
    have h := congrArg MixedCode.unaries
      (xzzSignedNandPlainInput_roundtrip source)
    simpa only [PlanarHom.HomogeneousSourceOrientation.eraseDomains]
      using h
  unfold xzzSignedMarkedValue MixedCode.evaluate factor
  simp only [hunaries, List.map_nil, List.prod_nil, mul_one,
    Finset.prod_const_one, one_mul]
  change (∑ σ : Fin source.val.vertices → Fin 2,
    (((xzzSignedNandPlainInput source).val.toPlanarHomMixedCode.edges).map
      (MixedCode.binaryValue source.val.vertices 1
        (fun _ first second =>
          (SymPlGH.Problem.GraphMatrix.independentSetNAND first second : ℚ)) σ)).prod *
      ((xzzSignedNandMarks source).map fun mark =>
        if σ mark = 0 then (1 : ℚ) else -1).prod) = _
  rw [hedges]
  apply Finset.sum_congr rfl
  intro σ _
  rw [xzzSignedNandMarks_prod]

/-- The signed marked value of the plain input is the Boolean value of the source. -/
theorem xzzSignedNandPlainInput_signedValue_bool
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    xzzSignedMarkedValue
        (xzzSignedNandPlainInput source)
        (xzzSignedNandMarks source) =
      source.val.evaluate source.property.1
        PlanarHom.SignedNandNumeric.matrices
        PlanarHom.SignedNandNumeric.unaries
        (fun _ => 1) := by
  rw [xzzSignedNandPlainInput_signedValue]
  have hmatrix :
      (fun (_ : Fin 1) (first second : Fin 2) =>
        (SymPlGH.Problem.GraphMatrix.independentSetNAND first second : ℚ)) =
      (fun label first second =>
        PlanarHom.SignedNandNumeric.matrices label
          (finTwoEquiv first) (finTwoEquiv second)) := by
    funext label first second
    fin_cases first <;> fin_cases second <;>
      norm_num [SymPlGH.Problem.GraphMatrix.independentSetNAND,
        PlanarHom.SignedNandNumeric.matrices,
        PlanarHom.SignedNandExactOneClause.nandWeight,
        finTwoEquiv]
  have hunary :
      (fun (_ : Fin 1) (bit : Fin 2) =>
        if bit = 0 then (1 : ℚ) else -1) =
      (fun label bit =>
        PlanarHom.SignedNandNumeric.unaries label (finTwoEquiv bit)) := by
    funext label bit
    fin_cases bit <;>
      norm_num [PlanarHom.SignedNandNumeric.unaries,
        PlanarHom.SignedNandExactOneClause.centerActivity,
        finTwoEquiv]
  rw [hmatrix, hunary]
  exact MixedCode.evaluate_colorReindex finTwoEquiv
    source.val source.property.1
      PlanarHom.SignedNandNumeric.matrices
      PlanarHom.SignedNandNumeric.unaries (fun _ => 1)

/-- The unconditional signed-NAND formula compiler supplies the exact
marked public plane graph and its source count. This is a semantic
source bridge; the paid interpolation query row remains separate. -/
def xzzSignedNandFormulaSource
    (formula : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hformula : PlanarHom.ParsimoniousNorOneInThree.NumericValid formula) :
    {g : MixedCode // g.PlanarValid 1 1} :=
  ⟨PlanarHom.SignedNandPlanarHardness.compile formula,
    PlanarHom.SignedNandPlanarHardness.compile_planar formula hformula⟩

/-- For a valid planar formula, the signed marked value of its signed NAND source is the number of
    its positive one-in-three solutions. -/
theorem xzzSignedNandFormula_signedValue
    (formula : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hformula : PlanarHom.ParsimoniousNorOneInThree.NumericValid formula) :
    xzzSignedMarkedValue
        (xzzSignedNandPlainInput
          (xzzSignedNandFormulaSource formula hformula))
        (xzzSignedNandMarks
          (xzzSignedNandFormulaSource formula hformula)) =
      (PlanarHom.CountingPositiveOneInThree.count formula : ℚ) := by
  rw [xzzSignedNandPlainInput_signedValue_bool]
  have h := PlanarHom.SignedNandPlanarHardness.compile_value
    formula hformula
  rw [MixedCode.totalEvaluation_valid _ _ _ _
    (PlanarHom.SignedNandPlanarHardness.compile_planar
      formula hformula).1] at h
  exact h

end
end SymPlGH.Bridge
