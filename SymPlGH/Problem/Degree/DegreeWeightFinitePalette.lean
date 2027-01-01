module

public import SymPlGH.Problem.Twin.TwinExpansion
public import SymPlGH.Problem.Twin.TwinContraction
public import SymPlGH.Problem.Degree.DegreeWeightedMomentProgram
public import SymPlGH.Problem.CommonMomentFactorProgram
public import PlanarHom.ListReverseMachines
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison

/-!
# A finite unary palette for degree-weighted planar GH

A supplied finite list of unary tables may cover every degree weight
vector. The label selected at each degree is part of the datum. One
unary occurrence per vertex then expresses the degree-weighted GH sum
as an ordinary fixed-language mixed sum, including loops and isolates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open scoped Classical

/-- A finite palette of complete vertex-weight vectors. This is a
mathematical finite-range certificate; a costed label selector is a
separate algorithmic resource. -/
structure FiniteDegreeWeightPalette {q : ℕ}
    (P : Presentation q)
    (weight : Fin q → ℕ → P.field.K) (labels : ℕ) where
  unary : Fin labels → Fin q → P.field.K
  label : ℕ → Fin labels
  agrees : ∀ colour degree,
    unary (label degree) colour = weight colour degree

variable {q labels : ℕ} {P : Presentation q}
  {weight : Fin q → ℕ → P.field.K}
  (D : FiniteDegreeWeightPalette P weight labels)

/-- Add exactly one unary occurrence at every public vertex. Edge
occurrences and their order are copied without change. -/
def FiniteDegreeWeightPalette.mixedCode
    (input : PlaneGraphInput) : MixedCode :=
  { input.val.toPlanarHomMixedCode with
    unaries := List.ofFn (fun vertex : Fin input.val.vertices =>
      (vertex.val,
        (D.label ((input.val.toGraph
          (Classical.choose input.property)).degree vertex)).val)) }

/-- The mixed code of a finite degree weight palette is valid. -/
theorem FiniteDegreeWeightPalette.mixedCode_valid
    (input : PlaneGraphInput) :
    (D.mixedCode input).Valid 1 labels := by
  constructor
  · exact (input.val.toPlanarHomMixedCode_valid
      (Classical.choose input.property)).1
  · intro unary hunary
    change unary ∈ List.ofFn (fun vertex : Fin input.val.vertices =>
      (vertex.val,
        (D.label ((input.val.toGraph
          (Classical.choose input.property)).degree vertex)).val)) at hunary
    obtain ⟨vertex, rfl⟩ := List.mem_ofFn.mp hunary
    exact ⟨vertex.isLt,
      (D.label ((input.val.toGraph
        (Classical.choose input.property)).degree vertex)).isLt⟩

/-- The mixed code of a plane graph input over a finite degree-weight palette is planar and valid. -/
theorem FiniteDegreeWeightPalette.mixedCode_planarValid
    (input : PlaneGraphInput) :
    (D.mixedCode input).PlanarValid 1 labels := by
  constructor
  · exact D.mixedCode_valid input
  · change input.val.toPlanarHomMixedCode.underlying.PlanarValid
    exact input.to_planar_hom_mixed_planar_valid.2

/-- The new unary occurrence product is precisely the declared
degree-dependent vertex factor, in canonical vertex order. -/
theorem FiniteDegreeWeightPalette.unaryProduct_eq
    (input : PlaneGraphInput)
    (σ : Fin input.val.vertices → Fin q) :
    (((D.mixedCode input).unaries.map
      (MixedCode.unaryValue input.val.vertices labels D.unary σ)).prod) =
      ∏ vertex : Fin input.val.vertices,
        weight (σ vertex)
          ((input.val.toGraph
            (Classical.choose input.property)).degree vertex) := by
  simp only [FiniteDegreeWeightPalette.mixedCode,
    List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro vertex _
  simp [MixedCode.unaryValue, D.agrees]

/-- The complete mixed-language value equals the original
degree-weighted planar GH value. The graph word is unchanged. -/
theorem FiniteDegreeWeightPalette.mixedCode_value
    (input : PlaneGraphInput) :
    (D.mixedCode input).evaluate (D.mixedCode_valid input)
      (fun _ : Fin 1 => P.interaction.table)
      D.unary (fun _ => 1) =
    degreeWeightedValue P weight input := by
  classical
  unfold MixedCode.evaluate degreeWeightedValue
    degreeWeightedGraphValue
  simp only [Finset.prod_const_one, one_mul]
  apply Finset.sum_congr rfl
  intro σ _
  have hunary := D.unaryProduct_eq input σ
  dsimp only [FiniteDegreeWeightPalette.mixedCode] at hunary ⊢
  simp only [GraphCode.toPlanarHomMixedCode] at hunary ⊢
  rw [hunary]
  have hedge :
      (((input.val.edges.map (fun ends =>
        (ends.1, (ends.2, 0)))).map
        (MixedCode.binaryValue input.val.vertices 1
          (fun _ : Fin 1 => P.interaction.table) σ)).prod) =
      ∏ edge : Fin input.val.edges.length,
        P.interaction.table
          (σ ((input.val.toGraph
            (Classical.choose input.property)).src edge))
          (σ ((input.val.toGraph
            (Classical.choose input.property)).dst edge)) := by
    conv_lhs => rw [← List.ofFn_get input.val.edges]
    simp only [List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro edge _
    have hends := (Classical.choose input.property) edge
    have hends' :
        input.val.edges[edge.val].1 < input.val.vertices ∧
          input.val.edges[edge.val].2 < input.val.vertices := by
      simpa only [List.get_eq_getElem] using hends
    simp [MixedCode.binaryValue, GraphCode.toGraph, hends']
  rw [hedge]

end SymPlGH.GHStatement
