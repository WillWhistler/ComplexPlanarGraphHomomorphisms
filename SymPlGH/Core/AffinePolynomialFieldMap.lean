module

public import SymPlGH.Core.AffinePolynomialTopology
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun

/-!
# Affine polynomial closures and coefficient fields

Extending a point's coefficients preserves membership in the
closure of the extended source. Conversely, membership in a
polynomially parametrized closure descends to the original
infinite field when the parametrization is defined there.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial
open scoped Classical BigOperators

variable {I J K L : Type} [Field K] [Field L]

/-- Apply the field map to every affine coordinate. -/
theorem coefficientMap_mem_polynomialClosure (f : K →+* L) (S : Set (I → K))
    (x : I → K) (member : x ∈ polynomialClosure S) :
    f ∘ x ∈ polynomialClosure ((fun z : I → K => f ∘ z) '' S) := by
  let : Algebra K L := f.toAlgebra
  let basis := Module.Free.chooseBasis K L
  intro p vanishes
  have tested (j : Module.Free.ChooseBasisIndex K L) :
      basis.coord j (eval (f ∘ x) p) = 0 := by
    let read := basis.coord j
    let pull : MvPolynomial I K := ∑ d ∈ p.support, monomial d (read (p.coeff d))
    have evaluate (z : I → K) : read (eval (f ∘ z) p) = eval z pull := by
      rw [MvPolynomial.eval_eq, map_sum]
      simp only [pull, map_sum, eval_monomial, Finsupp.prod]
      apply Finset.sum_congr rfl
      intro d _
      let weight := ∏ i ∈ d.support, z i ^ d i
      have lifted : (∏ i ∈ d.support, (f ∘ z) i ^ d i) = algebraMap K L weight := by
        change _ = f weight
        simp only [weight, map_prod, map_pow, Function.comp_apply]
      rw [lifted, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [evaluate]
    apply member pull
    intro z hz
    rw [← evaluate, vanishes _ ⟨z,hz,rfl⟩, map_zero]
  apply basis.repr.injective
  ext j
  exact (tested j).trans (by simp)

/-- Field extension is continuous for the affine polynomial
topologies, including when the extension has infinite degree. -/
theorem coefficientMap_affinePolynomialContinuous (f : K →+* L) :
    @Continuous _ _ (affinePolynomialTopology I K) (affinePolynomialTopology I L)
      (fun z : I → K => f ∘ z) := by
  let _ : TopologicalSpace (I → K) := affinePolynomialTopology I K
  let _ : TopologicalSpace (I → L) := affinePolynomialTopology I L
  apply continuous_iff_isClosed.mpr
  intro T closed
  apply (isClosed_affinePolynomialTopology_iff _).mpr
  apply Set.Subset.antisymm _ (subset_polynomialClosure _)
  intro x hx
  have mapMember := coefficientMap_mem_polynomialClosure f _ x hx
  have sub : (fun z : I → K => f ∘ z) '' ((fun z : I → K => f ∘ z) ⁻¹' T) ⊆ T :=
    Set.image_preimage_subset _ _
  exact ((isClosed_affinePolynomialTopology_iff T).mp closed) ▸ polynomialClosure_mono sub mapMember

end SymPlGH
