module

public import SymPlGH.Problem.Ising.IsingSheetPresentation
public import SymPlGH.Problem.Ising.IsingSiteQueryCompiler
public import SymPlGH.Problem.TieSheetCostedFP
public import PlanarHom.RadialPottsMachinePrimitives

/-!
# The exact factor for Ising sheet descent

The degree list is read in public vertex order. Each fixed Ising
coordinate requesting an insertion uses one bit of the half-degree.
All layer values are computed and multiplied in the original exact field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingSheet

open SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.RadialPotts.Numeric
open scoped BigOperators

private theorem fp_sites {layers : ℕ} (bits : Fin layers → Bool)
    (layer : Fin layers) :
    FP BitEncoding.unaryNat BitEncoding.bool (fun d => sites bits d layer) := by
  cases hbit : bits layer
  · simpa [sites, hbit] using fp_const BitEncoding.unaryNat BitEncoding.bool false
  · have htwo := fp_const BitEncoding.unaryNat BitEncoding.nat 2
    have hone := fp_const BitEncoding.unaryNat BitEncoding.nat 1
    have hhalf := fp_div PlanarHom.UnaryNatConversionMachine.fp_conversion htwo
    have hresidue := fp_mod hhalf htwo
    refine (fp_eq hresidue hone).congr (fun degree => ?_)
    simp [sites, hbit, Nat.odd_iff]

private theorem fp_siteList {layers : ℕ} (bits : Fin layers → Bool)
    (layer : Fin layers) :
    FP publicInputBits BitEncoding.bool.list
      (fun input : PlaneGraphInput =>
        List.ofFn (fun vertex : Fin input.val.vertices =>
          sites bits ((input.val.toGraph (Classical.choose input.property)).degree vertex)
            layer)) := by
  refine (fp_tieSheetDegreeList.comp (PlanarHom.ListMapMachines.fp_map
    BitEncoding.unaryNat BitEncoding.bool (fun d => sites bits d layer)
    (fp_sites bits layer))).congr (fun input => ?_)
  simp only [Function.comp_apply, tieSheetDegreeList_eq_ofFn, List.map_ofFn]
  rfl

/-- Product of the spin-inserted layer values on the original graph. -/
def scale {layers : ℕ} (F : ExactFieldPresentation) (weights : Fin layers → F.K)
    (bits : Fin layers → Bool) (input : PlaneGraphInput) : F.K :=
  ∏ layer, requestedSpinIsingValue F (weights layer) input (fun vertex =>
    sites bits ((input.val.toGraph (Classical.choose input.property)).degree vertex) layer)

/-- The scale of the given weights and bits is computable in polynomial time from the public input. -/
theorem fp_scale {layers : ℕ} (F : ExactFieldPresentation)
    (weights : Fin layers → F.K) (bits : Fin layers → Bool) :
    FP publicInputBits (numberFieldEncoding F.planarHomBasis) (scale F weights bits) := by
  apply fp_fixedFieldProduct publicInputBits F Finset.univ
  intro layer
  exact fp_requestedSpinIsingValue_of_siteWriters publicInputBits F
    (weights layer) id _ fp_publicPlanarHomGraphCode (fp_siteList bits layer)

end SymPlGH.IsingSheet
