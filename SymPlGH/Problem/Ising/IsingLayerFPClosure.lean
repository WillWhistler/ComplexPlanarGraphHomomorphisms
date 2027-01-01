module

public import SymPlGH.Problem.Ising.IsingLayerFactorization
public import PlanarHom.FixedFieldArithmeticMachines

/-!
# Fixed finite products of exact Ising clients

A fixed family of exact field-valued evaluators can be multiplied by a
standard polynomial-time TM2. Applied to the Ising layer identity,
this gives the closure theorem under explicit costed vertex-scalar
and per-layer evaluation resources.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open scoped BigOperators Classical

/-- A fixed finite product of exact field-valued FP functions is in FP.
The set of factors is program data, and field multiplication pays for
the output word. -/
theorem fp_fixedFieldProduct
    {α ι : Type} (encoding : PlanarHom.Complexity.BitEncoding α)
    (field : ExactFieldPresentation)
    (indices : Finset ι)
    (factor : α → ι → field.K)
    (hfactor : ∀ index,
      FP encoding (numberFieldEncoding field.planarHomBasis)
        (fun input => factor input index)) :
    FP encoding (numberFieldEncoding field.planarHomBasis)
      (fun input => ∏ index ∈ indices, factor input index) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
      simpa using fp_const encoding
        (numberFieldEncoding field.planarHomBasis) (1 : field.K)
  | @insert index rest hnot ih =>
      have hmul := ((hfactor index).pair ih).comp
        (PlanarHom.FixedFieldArithmetic.fp_multiplication
          field.planarHomBasis)
      exact hmul.congr (fun input => by
        simp [Finset.prod_insert, hnot])

/-- A costed scalar aggregate and costed requests for each fixed
Ising layer give a costed evaluator for their character-weighted
product graph sum. -/
theorem fp_layeredIsingSum_of_clients
    {α : Type} (encoding : PlanarHom.Complexity.BitEncoding α)
    (field : ExactFieldPresentation) (layerCount : ℕ)
    (graphInput : α → PlaneGraphInput)
    (weights : Fin layerCount → field.K)
    (scalar : (input : α) →
      Fin (graphInput input).val.vertices → field.K)
    (sites : (input : α) →
      Fin layerCount →
        Fin (graphInput input).val.vertices → Bool)
    (hscalar : FP encoding
      (numberFieldEncoding field.planarHomBasis)
      (fun input => ∏ vertex, scalar input vertex))
    (hlayer : ∀ layer : Fin layerCount,
      FP encoding (numberFieldEncoding field.planarHomBasis)
        (fun input =>
          requestedSpinIsingValue field (weights layer)
            (graphInput input) (sites input layer))) :
    FP encoding (numberFieldEncoding field.planarHomBasis)
      (fun input =>
        layeredIsingSum field
          ((graphInput input).val.toGraph
            (Classical.choose (graphInput input).property))
          weights (scalar input) (sites input)) := by
  have hprod : FP encoding
      (numberFieldEncoding field.planarHomBasis)
      (fun input =>
        ∏ layer : Fin layerCount,
          requestedSpinIsingValue field (weights layer)
            (graphInput input) (sites input layer)) := by
    exact fp_fixedFieldProduct encoding field Finset.univ
      (fun input layer =>
        requestedSpinIsingValue field (weights layer)
          (graphInput input) (sites input layer)) hlayer
  have hmul := (hscalar.pair hprod).comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication
      field.planarHomBasis)
  exact hmul.congr (fun input =>
    (layeredIsingSum_public_factor field (graphInput input)
      weights (scalar input) (sites input)).symm)

end SymPlGH.GHStatement
