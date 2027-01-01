module

public import SymPlGH.Literature.CompactOpeningInvertibleUnitAction
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.RadiusLiminf
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Real
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# The pointed action on the unit spectrum

The transport between the two unit actions is contravariant in tensor
order. Precomposition on the character space makes it a left action
of the pointed labels. The Gelfand chart identifies that transport with
pullback and supplies the passage through each orbit ideal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory WeakDual

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C]
variable {B : Type*} [CommCStarAlgebra B] [Star (End (𝟙_ C))]
variable (chart : End (𝟙_ C) ≃⋆ₐ[ℂ] B)

/-- Pull the Gelfand chart back to the raw endomorphisms of the unit. -/
def unitSpectrumChart : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[ℂ] C(characterSpace ℂ B, ℂ) :=
  End.linearEquiv.symm.trans
    ((chart.toAlgEquiv.trans (gelfandStarTransform B).toAlgEquiv).toLinearEquiv)

/-- The spectrum chart of a unit endomorphism `u` at a character `x` is the value of `x` at the
    image of `u` under the chart. -/
@[simp]
theorem unitSpectrumChart_apply (u : 𝟙_ C ⟶ 𝟙_ C) (x : characterSpace ℂ B) :
    unitSpectrumChart chart u x = x (chart (End.of u)) := rfl

/-- The unit spectrum chart is multiplicative. -/
theorem unitSpectrumChart_comp (u v : 𝟙_ C ⟶ 𝟙_ C) :
    unitSpectrumChart chart (u ≫ v) = unitSpectrumChart chart u * unitSpectrumChart chart v := by
  apply ContinuousMap.ext
  intro x
  simp only [unitSpectrumChart_apply, _root_.mul_apply]
  rw [show End.of (u ≫ v) = End.of v * End.of u from rfl, map_mul, map_mul, mul_comm]

variable (D : MonoidalDagger C)
variable (starHom : ∀ z : End (𝟙_ C), (star z).asHom = D.adjoint z.asHom)

include starHom in
/-- The unit spectrum chart sends adjoints to conjugates. -/
theorem unitSpectrumChart_adjoint (u : 𝟙_ C ⟶ 𝟙_ C) :
    unitSpectrumChart chart (D.adjoint u) = star (unitSpectrumChart chart u) := by
  apply ContinuousMap.ext
  intro x
  change x (chart (End.of (D.adjoint u))) = star (x (chart (End.of u)))
  have eq : End.of (D.adjoint u) = star (End.of u) :=
    End.ext (starHom (End.of u)).symm
  rw [eq, map_star, map_star]

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The continuous character-space map associated to a tensor-invertible object. -/
def unitSpectrumMap {W : C} (h : TensorInverse W) :
    C(characterSpace ℂ B, characterSpace ℂ B) :=
  CharacterSpace.compContinuousMap
    (chart.symm.trans ((unitTransportStar D starHom h).trans chart)).toStarAlgHom

/-- The spectrum map of `h` sends a character `x` to `z ↦ x (chart (T (chart.symm z)))`, where `T`
    is the unit transport of `h`. -/
@[simp]
theorem unitSpectrumMap_apply_apply {W : C} (h : TensorInverse W) (x : characterSpace ℂ B) (z : B) :
    unitSpectrumMap chart D starHom h x z = x (chart (unitTransportStar D starHom h (chart.symm z))) :=
  rfl

/-- The spectrum chart of the transport of `u` along a tensor inverse `h` is the spectrum chart of
    `u` composed with the spectrum map of `h`. -/
theorem unitSpectrumChart_transport {W : C} (h : TensorInverse W) (u : 𝟙_ C ⟶ 𝟙_ C) :
    unitSpectrumChart chart (unitTransportLinear h u) =
      (unitSpectrumChart chart u).comp (unitSpectrumMap chart D starHom h) := by
  apply ContinuousMap.ext
  intro x
  simp only [unitSpectrumChart_apply, ContinuousMap.comp_apply, unitSpectrumMap_apply_apply,
    StarAlgEquiv.symm_apply_apply]
  rfl

section GroupAction

variable {A : Type*} [Group A] (L : A → C) (inverse : ∀ a, TensorInverse (L a))
variable (unitIso : L 1 ≅ 𝟙_ C) (tensorIso : ∀ a b, L a ⊗ L b ≅ L (a*b))

/-- The group action on the unit spectrum induced by the two unit
actions of the invertible labels. -/
@[instance_reducible]
def unitSpectrumMulAction : MulAction A (characterSpace ℂ B) where
  smul a x := unitSpectrumMap chart D starHom (inverse a) x
  one_smul x := by
    apply CharacterSpace.ext
    intro z
    change x (chart (unitTransportStar D starHom (inverse 1) (chart.symm z))) = x z
    rw [unitTransportStar_iso D starHom (inverse 1) (TensorInverse.unit (C := C)) unitIso,
      unitTransportStar_unit]
    change x (chart (chart.symm z)) = x z
    rw [StarAlgEquiv.apply_symm_apply]
  mul_smul a b x := by
    apply CharacterSpace.ext
    intro z
    change x (chart (unitTransportStar D starHom (inverse (a*b)) (chart.symm z))) =
      x (chart (unitTransportStar D starHom (inverse b)
        (chart.symm (chart (unitTransportStar D starHom (inverse a) (chart.symm z))))))
    rw [← unitTransportStar_iso D starHom ((inverse a).tensor (inverse b)) (inverse (a*b)) (tensorIso a b),
      unitTransportStar_tensor, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply]

/-- Each generating label passes the ideal of an orbit for the
induced spectral action. -/
theorem passesUnitIdeal_of_unitSpectrumAction (y : characterSpace ℂ B) (a : A) :
    letI := unitSpectrumMulAction chart D starHom L inverse unitIso tensorIso
    PassesUnitIdeal (orbitScalarIdeal (A := A) (unitSpectrumChart chart) y) (L a) := by
  let := unitSpectrumMulAction chart D starHom L inverse unitIso tensorIso
  apply passesUnitIdeal_of_orbitAction (unitSpectrumChart chart) y (L a) a
    (unitSpectrumMap chart D starHom (inverse a)) (fun _ => rfl)
  intro u
  rw [← unitSpectrumChart_transport chart D starHom (inverse a),
    LinearEquiv.symm_apply_apply, rightUnitEnd_unitTransport]

end GroupAction

end SymPlGH.CompactOpening
