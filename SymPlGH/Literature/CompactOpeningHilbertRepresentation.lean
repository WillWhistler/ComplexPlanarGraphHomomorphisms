module

public import SymPlGH.Literature.CompactOpeningSquareBounds
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Hilbert representations and algebraic square bounds

A dagger representation takes values in bounded operators on Hilbert
spaces of a fixed universe. Evaluating its image at a vector gives a
positive functional on the algebraic squares. Every algebraic square
bound therefore bounds the operator norm in every representation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger

open CategoryTheory ContinuousLinearMap
open scoped InnerProductSpace

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- A complex-linear dagger representation by bounded Hilbert-space operators. -/
structure HilbertStarRepresentation (d : ComplexDagger C) where
  obj : C → Type w
  [normed : ∀ X, NormedAddCommGroup (obj X)]
  [inner : ∀ X, InnerProductSpace ℂ (obj X)]
  [complete : ∀ X, CompleteSpace (obj X)]
  map : ∀ {X Y : C}, (X ⟶ Y) →ₗ[ℂ] (obj X →L[ℂ] obj Y)
  map_id : ∀ X, map (𝟙 X) = ContinuousLinearMap.id ℂ (obj X)
  map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = (map g).comp (map f)
  map_adjoint : ∀ {X Y : C} (f : X ⟶ Y), map (d.adjoint f) = (map f).adjoint

attribute [instance] HilbertStarRepresentation.normed HilbertStarRepresentation.inner
  HilbertStarRepresentation.complete

namespace HilbertStarRepresentation

variable {d : ComplexDagger C} {X Y : C} (R : HilbertStarRepresentation.{u,v,w} d)

/-- The representation on zero Hilbert spaces supplies a point in the
space of representations at every Hilbert universe. -/
def zero : HilbertStarRepresentation.{u,v,w} d where
  obj _ := PUnit.{w+1}
  map := 0
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _
  map_adjoint _ := Subsingleton.elim _ _

private def vectorFunctional (x : R.obj X) : (X ⟶ X) →ₗ[ℂ] ℂ :=
  (innerSL ℂ x).toLinearMap.comp ((ContinuousLinearMap.apply ℂ (R.obj X) x).toLinearMap.comp R.map)

private theorem vectorFunctional_apply (x : R.obj X) (a : X ⟶ X) :
    R.vectorFunctional x a = ⟪x, R.map a x⟫_ℂ := rfl

private theorem inner_map_square (x : R.obj X) (f : X ⟶ Y) :
    (⟪x, R.map (f ≫ d.adjoint f) x⟫_ℂ).re = ‖R.map f x‖ ^ 2 := by
  rw [R.map_comp, R.map_adjoint]
  exact (ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right (R.map f) x).symm

/-- Each square bound gives the same operator norm bound in every
bounded Hilbert dagger representation. -/
theorem norm_map_le_of_squareBound {f : X ⟶ Y} {r : ℝ} (hf : d.SquareBound f r) :
    ‖R.map f‖ ≤ Real.sqrt r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg r)
  intro x
  have positive (Z : C) (g : X ⟶ Z) : 0 ≤ (R.vectorFunctional x (g ≫ d.adjoint g)).re := by
    rw [R.vectorFunctional_apply, R.inner_map_square]
    exact sq_nonneg _
  have normSelf : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have h := d.nonneg_on_squares (R.vectorFunctional x) positive hf.2
  rw [R.vectorFunctional_apply, map_sub, map_smul, sub_apply,
    smul_apply, inner_sub_right, inner_smul_right, R.map_id,
    ContinuousLinearMap.id_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, R.inner_map_square, normSelf] at h
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt hf.1]
  exact sub_nonneg.mp h


section Pullback

universe u' v'

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D]
variable {e : ComplexDagger D} (T : HilbertStarRepresentation.{u',v',w} e)
variable (F : C ⥤ D) [F.Additive] [F.Linear ℂ]
  (dagger : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adjoint f) = e.adjoint (F.map f))

/-- Pull a bounded Hilbert representation back along a linear dagger functor. -/
def pullback : HilbertStarRepresentation.{u,v,w} d where
  obj X := T.obj (F.obj X)
  map := T.map.comp (F.mapLinearMap ℂ)
  map_id X := by
    change T.map (F.map (𝟙 X)) = _
    rw [F.map_id, T.map_id]
  map_comp f g := by
    change T.map (F.map (f ≫ g)) = (T.map (F.map g)).comp (T.map (F.map f))
    rw [F.map_comp, T.map_comp]
  map_adjoint f := by
    change T.map (F.map (d.adjoint f)) = (T.map (F.map f)).adjoint
    rw [dagger, T.map_adjoint]

/-- The pullback representation sends `f` to the representation of `F f`. -/
@[simp]
theorem pullback_map (f : X ⟶ Y) : (T.pullback F dagger).map f = T.map (F.map f) := rfl

end Pullback

end HilbertStarRepresentation

end SymPlGH.ComplexDagger
