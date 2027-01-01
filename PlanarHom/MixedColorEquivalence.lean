/-
Adapted from `planar-homomorphisms-lean/PlanarHom/MixedColorEquivalence.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.MixedParallelSemantics
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators
namespace PlanarHom.Complexity.MixedCode
variable {C D R:Type} [Fintype C] [Fintype D] [CommSemiring R] {bt ut:ℕ}
theorem evaluate_color_equiv (e:C≃D) (g:MixedCode) (hg:g.Valid bt ut)
    (M:Fin bt→Matrix D D R) (U:Fin ut→D→R) (w:D→R) :
    g.evaluate hg (fun l i j=>M l (e i) (e j)) (fun l i=>U l (e i)) (fun i=>w (e i))=
      g.evaluate hg M U w := by
  unfold evaluate
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ : Fin g.vertices=>e))
  intro σ
  congr 2
theorem matrix_power_color_equiv [DecidableEq C] [DecidableEq D]
    (e:C≃D) (B:Matrix D D R) (n:ℕ) :
    (show Matrix C C R from fun i j=>B (e i) (e j))^n=fun i j=>(B^n) (e i) (e j) := by
  exact ((Matrix.reindexAlgEquiv R R e.symm).map_pow B n).symm
end PlanarHom.Complexity.MixedCode
