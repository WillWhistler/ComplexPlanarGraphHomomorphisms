module

public import SymPlGH.Literature.NeutralReconstructionPolarMatrix
public import SymPlGH.Literature.CompactOpeningSquareBounds
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.RadiusLiminf
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# Algebraic square bounds from a faithful matrix read

The identity of a split carrier reads as a matrix projection.
Compress the ambient spectral bound to that projection and use
polynomial functional calculus on the original endomorphism.
-/

@[expose] public section

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.ComplexDagger

open CategoryTheory
open scoped Classical ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  (d : ComplexDagger C) (index : C → Type w)
  [∀ X, Fintype (index X)] [∀ X, DecidableEq (index X)]
  (read : ∀ X Y, (X ⟶ Y) →ₗ[ℂ] Matrix (index Y) (index X) ℂ)
  (comp : ∀ {X Y W : C} (f : X ⟶ Y) (g : Y ⟶ W), read X W (f ≫ g) = read Y W g * read X Y f)

include comp in
private theorem read_aeval_compress {X : C} (a : X ⟶ X) (p : Polynomial ℂ) :
    read X X (Polynomial.aeval (End.of a) p).asHom =
      Polynomial.aeval (read X X a) p * read X X (𝟙 X) := by
  have power (n : ℕ) : read X X ((End.of a) ^ n).asHom = (read X X a)^n * read X X (𝟙 X) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (End.of a), pow_succ' (read X X a)]
      change read X X (((End.of a)^n).asHom ≫ a) = _
      rw [comp, ih, Matrix.mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    change read X X ((Polynomial.aeval (End.of a) p).asHom + (Polynomial.aeval (End.of a) q).asHom) = _
    rw [map_add, hp, hq, Matrix.add_mul]
  | monomial n z =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def]
    change read X X (z • ((End.of a)^n).asHom) = _
    rw [map_smul, power, Matrix.smul_mul]

include comp in
private theorem exists_read_sqrt_ofProjection {X : C} (a : X ⟶ X) (positive : (read X X a).PosSemidef) :
    ∃ b : X ⟶ X, read X X b = CFC.sqrt (read X X a) := by
  let A := read X X a
  let P := read X X (𝟙 X)
  have support : A * P = A := (comp (𝟙 X) a).symm.trans (congrArg (read X X) (Category.id_comp a))
  have cross : (1 - P) * (0 : Matrix (index X) (index X) ℂ) = A * (1 - P) := by
    rw [Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_one, support, sub_self]
  have root := NeutralReconstruction.matrix_sqrt_intertwine Matrix.PosSemidef.zero positive (1 - P) cross
  rw [CFC.sqrt_zero, Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_one] at root
  have rootSupport : CFC.sqrt A * P = CFC.sqrt A := (sub_eq_zero.mp root.symm).symm
  obtain ⟨p, shape, _⟩ := NeutralReconstruction.exists_commonMatrixSqrtPolynomial positive positive
  exact ⟨(Polynomial.aeval (End.of a) p).asHom,
    (read_aeval_compress index read comp a p).trans ((congrArg (· * P) shape.symm).trans rootSupport)⟩

variable (adjoint : ∀ {X Y : C} (f : X ⟶ Y), read Y X (d.adjoint f) = (read X Y f)ᴴ)
  (faithful : ∀ X Y, Function.Injective (read X Y))

include comp adjoint faithful in
/-- A faithful finite dagger matrix read gives an algebraic bound
on every arrow even when the identities are proper projections. -/
theorem squareBound_of_projectedMatrixRead {X Y : C} (f : X ⟶ Y) : ∃ r : ℝ, d.SquareBound f r := by
  let a := f ≫ d.adjoint f
  let A := read X X a
  let P := read X X (𝟙 X)
  let r : ℝ := ‖A‖
  have Pstar : Pᴴ = P := (adjoint (𝟙 X)).symm.trans (congrArg (read X X) (d.adjoint_id X))
  have Pidem : P * P = P := (comp (𝟙 X) (𝟙 X)).symm.trans (congrArg (read X X) (Category.comp_id _))
  have right : A * P = A := (comp (𝟙 X) a).symm.trans (congrArg (read X X) (Category.id_comp a))
  have left : P * A = A := (comp a (𝟙 X)).symm.trans (congrArg (read X X) (Category.comp_id a))
  have Apos : A.PosSemidef := by
    change (read X X (f ≫ d.adjoint f)).PosSemidef
    rw [comp, adjoint]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have self : IsSelfAdjoint A := by
    change star A = A
    simpa only [Matrix.star_eq_conjTranspose] using Apos.isHermitian.eq
  have le : A ≤ algebraMap ℝ (Matrix (index X) (index X) ℂ) r :=
    self.le_algebraMap_norm_self
  have pos := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr le)).conjTranspose_mul_mul_same P
  have scalarRead : algebraMap ℝ (Matrix (index X) (index X) ℂ) r =
      (r : ℂ) • (1 : Matrix (index X) (index X) ℂ) := by
    ext i j
    by_cases same : i = j
    · subst j
      simp [Matrix.algebraMap_matrix_apply, Matrix.smul_apply]
    · simp [Matrix.algebraMap_matrix_apply, Matrix.smul_apply, Matrix.one_apply_ne same, same]
  have value : read X X ((r : ℂ) • 𝟙 X - a) = Pᴴ * (algebraMap ℝ _ r - A) * P := by
    rw [map_sub, map_smul, Pstar, scalarRead, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Pidem, left, right]
  obtain ⟨b, read_b⟩ := exists_read_sqrt_ofProjection index read comp ((r : ℂ) • 𝟙 X - a) (value ▸ pos)
  refine ⟨r, norm_nonneg _, ?_⟩
  have eq : b ≫ d.adjoint b = (r : ℂ) • 𝟙 X - a := by
    apply faithful
    have positiveRead : 0 ≤ read X X ((r : ℂ) • 𝟙 X - a) :=
      Matrix.nonneg_iff_posSemidef.mpr (value ▸ pos)
    rw [comp, adjoint, read_b, ← Matrix.star_eq_conjTranspose,
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq, CFC.sqrt_mul_sqrt_self _ positiveRead]
  exact eq ▸ d.square_mem b

end SymPlGH.ComplexDagger
