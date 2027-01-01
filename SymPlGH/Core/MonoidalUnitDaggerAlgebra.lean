module

public import SymPlGH.Core.FaithfulGramCharacterSpectrum
public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import SymPlGH.Core.ScalarCompComm
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn
public import Mathlib.Topology.WithTopology

/-!
# The scalar algebra of a monoidal dagger category

The scalars commute (`MonoidalUnit.scalar_comp_comm`), so they form a
commutative ring. Its actual adjoint is the involution on the
scalar algebra. In finite dimensions Gram faithfulness then
gives the finite character decomposition.
-/

@[expose] public section

namespace SymPlGH.MonoidalUnit

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

local notation "U" => 𝟙_ C

variable [Preadditive C] [Linear ℂ C]

/-- The scalar ring has the endomorphism operations. -/
abbrev scalarCommRing : CommRing (End (U)) :=
  { (inferInstance : Ring (End (U))) with
    mul_comm a b := End.ext (scalar_comp_comm b.asHom a.asHom) }

/-- The complex scalar structure uses the host linear maps. -/
abbrev scalarAlgebra : Algebra ℂ (End (U)) :=
  Algebra.ofModule
    (fun r a b => by
      apply End.ext
      simp only [End.mul_asHom, End.smul_asHom, Linear.comp_smul])
    (fun r a b => by
      apply End.ext
      simp only [End.mul_asHom, End.smul_asHom, Linear.smul_comp])

variable (D : MonoidalDagger C)

/-- The unit involution is the given categorical dagger. -/
abbrev scalarStarRing : StarRing (End (U)) where
  star f := End.of (D.adjoint f.asHom)
  star_involutive f := End.ext (D.adjoint_adjoint f.asHom)
  star_mul a b := End.ext (D.adjoint_comp b.asHom a.asHom)
  star_add a b := End.ext (map_add D.adjoint a.asHom b.asHom)

/-- A finite unit with faithful Gram has one exact coordinate for
each maximal-spectrum character. -/
noncomputable def scalarCharacterSpectrum [Module.Finite ℂ (End (U))]
    (faithful : ∀ f : (U) ⟶ (U), f ≫ D.adjoint f = 0 → f = 0) :
    let : CommRing (End (U)) := scalarCommRing
    let : Algebra ℂ (End (U)) := scalarAlgebra
    End (U) ≃ₐ[ℂ] MaximalSpectrum (End (U)) → ℂ := by
  let : CommRing (End (U)) := scalarCommRing
  let : Algebra ℂ (End (U)) := scalarAlgebra
  let : StarRing (End (U)) := scalarStarRing D
  change End (U) ≃ₐ[ℂ] MaximalSpectrum (End (U)) → ℂ
  refine faithfulGramCharacterSpectrum ℂ ?_
  intro a zero
  have read : D.adjoint a.asHom ≫ a.asHom = 0 := congrArg End.asHom zero
  have gram : D.adjoint a.asHom ≫ D.adjoint (D.adjoint a.asHom) = 0 := by
    rw [D.adjoint_adjoint]
    exact read
  have vanished := faithful (D.adjoint a.asHom) gram
  apply End.ext
  change a.asHom = 0
  simpa only [D.adjoint_adjoint, map_zero] using congrArg D.adjoint vanished

end SymPlGH.MonoidalUnit
