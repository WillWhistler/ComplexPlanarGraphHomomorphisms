/-
Adapted from `planar-homomorphisms-lean/PlanarHom/FiniteGraphCycleDuality.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.PottsRandomCluster
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-! Finite primal/dual cycle-cut exactness. Connected incidence matrices
have the proved rank vertex-count minus one. Boundary compatibility therefore
gives the universal Euler upper bound, and equality forces every primal cycle
to be the boundary of an actual dual vertex subset over ZMod 2. -/

@[expose] public section

noncomputable section
open scoped BigOperators
open Matrix Module
namespace PlanarHom.MultiGraph
variable {V E F K : Type*} [Fintype V] [Fintype E] [Fintype F] [Field K]

def coboundaryMatrix (K : Type*) [Field K] (G : MultiGraph V E) : Matrix E V K := by
  classical
  exact fun e v => (if G.src e=v then 1 else 0)-(if G.dst e=v then 1 else 0)

theorem coboundaryMatrix_apply (G : MultiGraph V E) (f : V → K) (e : E) :
    (G.coboundaryMatrix K).mulVec f e=f (G.src e)-f (G.dst e) := by
  classical
  simp [coboundaryMatrix,Matrix.mulVec,dotProduct,sub_mul,ite_mul,Finset.sum_sub_distrib]

def constantLinear (K V : Type*) [Field K] : K →ₗ[K] (V → K) where
  toFun k _ := k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coboundary_ker_eq_constants (G : MultiGraph V E) (root : V)
    (hconn : ∀ u v, G.componentSetoid Finset.univ u v) :
    LinearMap.ker (G.coboundaryMatrix K).mulVecLin=LinearMap.range (constantLinear K V) := by
  classical
  ext f
  constructor
  · intro hf
    have hedge : G.EdgeConstant Finset.univ f := by
      intro e he
      have hh := congrFun (show (G.coboundaryMatrix K).mulVec f=0 from hf) e
      rw [G.coboundaryMatrix_apply] at hh
      exact sub_eq_zero.mp hh
    refine ⟨f root,?_⟩
    funext v
    exact G.edgeConstant_respects Finset.univ f hedge (hconn root v)
  · rintro ⟨k,rfl⟩
    change (G.coboundaryMatrix K).mulVec (fun _ => k)=0
    funext e
    rw [G.coboundaryMatrix_apply]
    simp

theorem coboundary_rank_add_one (G : MultiGraph V E) (root : V)
    (hconn : ∀ u v, G.componentSetoid Finset.univ u v) :
    (G.coboundaryMatrix K).rank+1=Fintype.card V := by
  have hinj : Function.Injective (constantLinear K V) := by
    intro x y h
    exact congrFun h root
  have hr : finrank K (LinearMap.range (constantLinear K V))=1 := by
    rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_self]
  have hn := (G.coboundaryMatrix K).mulVecLin.finrank_range_add_finrank_ker
  rw [G.coboundary_ker_eq_constants root hconn,hr,Module.finrank_pi,Matrix.finrank_range_mulVecLin] at hn
  exact hn

/-- Actual signed face-boundary compatibility expressed as a matrix identity. -/
def CycleDualCompatible (G : MultiGraph V E) (D : MultiGraph F E) : Prop :=
  (G.coboundaryMatrix K).transpose * D.coboundaryMatrix K=0

theorem dual_range_le_primal_kernel (G : MultiGraph V E) (D : MultiGraph F E)
    (hclosed : CycleDualCompatible (K:=K) G D) :
    LinearMap.range (D.coboundaryMatrix K).mulVecLin ≤ LinearMap.ker (G.coboundaryMatrix K).transpose.mulVecLin := by
  rintro x ⟨f,rfl⟩
  change (G.coboundaryMatrix K).transpose.mulVec ((D.coboundaryMatrix K).mulVec f)=0
  rw [Matrix.mulVec_mulVec,hclosed]
  simp

/-- Universal connected orientable-map Euler upper bound, derived from the
literal primal and dual incidences rather than an assumed surface theorem. -/
theorem cycleDual_euler_le (G : MultiGraph V E) (D : MultiGraph F E) (root : V) (face : F)
    (hG : ∀ u v, G.componentSetoid Finset.univ u v)
    (hD : ∀ u v, D.componentSetoid Finset.univ u v)
    (hclosed : CycleDualCompatible (K:=K) G D) :
    Fintype.card V+Fintype.card F≤Fintype.card E+2 := by
  have hgr := G.coboundary_rank_add_one (K:=K) root hG
  have hdr := D.coboundary_rank_add_one (K:=K) face hD
  have hle := Submodule.finrank_mono (G.dual_range_le_primal_kernel D hclosed)
  have hn := (G.coboundaryMatrix K).transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at hn
  rw [Matrix.rank_transpose,Module.finrank_pi] at hn
  rw [Matrix.finrank_range_mulVecLin] at hle
  omega

/-- At the actual sphere Euler equality, every primal cycle has an actual
face potential whose dual coboundary is precisely that cycle. -/
theorem cycleDual_exact_of_euler (G : MultiGraph V E) (D : MultiGraph F E) (root : V) (face : F)
    (hG : ∀ u v, G.componentSetoid Finset.univ u v)
    (hD : ∀ u v, D.componentSetoid Finset.univ u v)
    (hclosed : CycleDualCompatible (K:=K) G D)
    (heuler : Fintype.card V+Fintype.card F=Fintype.card E+2) :
    LinearMap.range (D.coboundaryMatrix K).mulVecLin=LinearMap.ker (G.coboundaryMatrix K).transpose.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq (G.dual_range_le_primal_kernel D hclosed)
  have hgr := G.coboundary_rank_add_one (K:=K) root hG
  have hdr := D.coboundary_rank_add_one (K:=K) face hD
  have hn := (G.coboundaryMatrix K).transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at hn
  rw [Matrix.rank_transpose,Module.finrank_pi] at hn
  rw [Matrix.finrank_range_mulVecLin]
  omega

theorem exists_normalized_dual_potential (G : MultiGraph V E) (D : MultiGraph F E) (root : V) (face : F)
    (hG : ∀ u v, G.componentSetoid Finset.univ u v)
    (hD : ∀ u v, D.componentSetoid Finset.univ u v)
    (hclosed : CycleDualCompatible (K:=K) G D)
    (heuler : Fintype.card V+Fintype.card F=Fintype.card E+2)
    (cycle : E → K) (hcycle : (G.coboundaryMatrix K).transpose.mulVec cycle=0) :
    ∃ f : F → K, f face=0 ∧ (D.coboundaryMatrix K).mulVec f=cycle := by
  have hm : cycle∈LinearMap.range (D.coboundaryMatrix K).mulVecLin := by
    rw [G.cycleDual_exact_of_euler D root face hG hD hclosed heuler]
    exact hcycle
  obtain ⟨f,hf⟩ := hm
  refine ⟨fun x => f x-f face,sub_self _,?_⟩
  funext e
  rw [D.coboundaryMatrix_apply]
  have hh := congrFun hf e
  change (D.coboundaryMatrix K).mulVec f e=cycle e at hh
  rw [D.coboundaryMatrix_apply] at hh
  exact (by linear_combination hh)

end PlanarHom.MultiGraph
