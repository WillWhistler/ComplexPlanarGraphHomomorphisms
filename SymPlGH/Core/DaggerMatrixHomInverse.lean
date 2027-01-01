module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# Polynomial inverses for dagger-closed matrix Hom spaces

On the spectrum of a Gram matrix, interpolate the total reciprocal,
which is zero at the zero eigenvalue. Multiplication of the resulting
matrix polynomial by the adjoint gives a Moore–Penrose inverse.
Endomorphism spaces closed under composition and containing the
identity are closed under polynomial evaluation, so this inverse belongs to the
original space of reverse morphisms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical ComplexOrder Matrix

private theorem matrix_aeval_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (values : I → ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal values) p =
      Matrix.diagonal (fun i => p.eval (values i)) := by
  have read := Polynomial.aeval_algHom_apply
    (Matrix.diagonalAlgHom (n := I) (α := ℂ) ℂ) values p
  change Polynomial.aeval (Matrix.diagonal values) p =
    Matrix.diagonal (Polynomial.aeval values p) at read
  rw [read, Polynomial.aeval_pi_apply]
  rfl

private theorem matrix_conjRealDiagonal_isHermitian {I : Type*}
    [Fintype I] [DecidableEq I]
    (conjugate : Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix I I ℂ) (values : I → ℝ) :
    (conjugate (Matrix.diagonal (fun i => (values i : ℂ)))).IsHermitian := by
  have hermitian : (Matrix.diagonal (fun i => (values i : ℂ))).IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    simp [isSelfAdjoint_iff]
  change star (conjugate _) = conjugate _
  rw [← map_star, hermitian.star_eq]

/-- A rectangular complex matrix has a Moore–Penrose inverse of the
form `p(f†f) f†` for a complex polynomial `p`. -/
theorem exists_matrixPolynomialMoorePenroseInverse
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : Matrix J I ℂ) :
    ∃ p : Polynomial ℂ,
      let g := Polynomial.aeval (fᴴ * f) p * fᴴ
      f * g * f = f ∧ g * f * g = g ∧
        (f * g).IsHermitian ∧ (g * f).IsHermitian := by
  let gram := fᴴ * f
  let hermitian := Matrix.isHermitian_conjTranspose_mul_self f
  let eigenvalue (i : I) : ℂ := hermitian.eigenvalues i
  let spectrum := Finset.univ.image eigenvalue
  let p := Lagrange.interpolate spectrum id (fun z : ℂ => z⁻¹)
  have values (i : I) : p.eval (eigenvalue i) = (eigenvalue i)⁻¹ := by
    apply Lagrange.eval_interpolate_at_node (v := id) (r := fun z : ℂ => z⁻¹)
      Function.injective_id.injOn
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let conjugate := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hermitian.eigenvectorUnitary
  let inverseGram := Polynomial.aeval gram p
  have gramRead : gram = conjugate (Matrix.diagonal eigenvalue) := hermitian.spectral_theorem
  have inverseRead : inverseGram = conjugate (Matrix.diagonal (fun i => (eigenvalue i)⁻¹)) := by
    dsimp only [inverseGram]
    rw [gramRead, Polynomial.aeval_algHom_apply, matrix_aeval_diagonal]
    simp_rw [values]
  have firstGram : gram * inverseGram * gram = gram := by
    rw [gramRead, inverseRead, ← map_mul, ← map_mul,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_mul_cancel]
  have secondGram : inverseGram * gram * inverseGram = inverseGram := by
    rw [gramRead, inverseRead, ← map_mul, ← map_mul,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    apply congrArg (fun v : I → ℂ => conjugate (Matrix.diagonal v))
    funext i
    simpa only [inv_inv] using mul_inv_mul_cancel (eigenvalue i)⁻¹
  have inverseHermitian : inverseGram.IsHermitian := by
    rw [inverseRead]
    simpa only [eigenvalue, Complex.ofReal_inv] using
      matrix_conjRealDiagonal_isHermitian conjugate (fun i => (hermitian.eigenvalues i)⁻¹)
  have first : f * (inverseGram * gram) = f := by
    have killed : gram * (inverseGram * gram - 1) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, firstGram, Matrix.mul_one, sub_self]
    have vanish := (Matrix.conjTranspose_mul_self_mul_eq_zero f _).mp killed
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at vanish
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · change f * (inverseGram * fᴴ) * f = f
    simpa only [gram, Matrix.mul_assoc] using first
  · change (inverseGram * fᴴ) * f * (inverseGram * fᴴ) = inverseGram * fᴴ
    calc
      _ = (inverseGram * gram * inverseGram) * fᴴ := by
        simp only [gram, Matrix.mul_assoc]
      _ = _ := by rw [secondGram]
  · change (f * (inverseGram * fᴴ))ᴴ = f * (inverseGram * fᴴ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, inverseHermitian.eq, Matrix.mul_assoc]
  · change ((inverseGram * fᴴ) * f).IsHermitian
    rw [Matrix.mul_assoc, ← show gram = fᴴ * f from rfl,
      inverseRead, gramRead, ← map_mul, Matrix.diagonal_mul_diagonal]
    simpa only [Pi.mul_apply, eigenvalue, Complex.ofReal_mul, Complex.ofReal_inv] using
      matrix_conjRealDiagonal_isHermitian conjugate
        (fun i => (hermitian.eigenvalues i)⁻¹ * hermitian.eigenvalues i)

/-- Dagger, identity and composition closure of concrete linear Hom
spaces suffice to keep a polynomial Moore–Penrose inverse in the
reverse space. Matrices have their target index first. -/
theorem daggerClosedMatrixHom_exists_polynomialInverse
    {O : Type*} (index : O → Type*) [∀ X, Fintype (index X)] [∀ X, DecidableEq (index X)]
    (homSpace : ∀ X Y, Submodule ℂ (Matrix (index Y) (index X) ℂ))
    (identities : ∀ X, 1 ∈ homSpace X X)
    (composition : ∀ {X Y Z} {f : Matrix (index Y) (index X) ℂ}
        {g : Matrix (index Z) (index Y) ℂ},
      f ∈ homSpace X Y → g ∈ homSpace Y Z → g * f ∈ homSpace X Z)
    (dagger : ∀ {X Y} {f : Matrix (index Y) (index X) ℂ},
      f ∈ homSpace X Y → fᴴ ∈ homSpace Y X)
    {X Y} (f : Matrix (index Y) (index X) ℂ) (member : f ∈ homSpace X Y) :
    ∃ p : Polynomial ℂ,
      let g := Polynomial.aeval (fᴴ * f) p * fᴴ
      g ∈ homSpace Y X ∧ f * g * f = f ∧ g * f * g = g ∧
        (f * g).IsHermitian ∧ (g * f).IsHermitian := by
  obtain ⟨p, inverse⟩ := exists_matrixPolynomialMoorePenroseInverse f
  let endomorphism : Subalgebra ℂ (Matrix (index X) (index X) ℂ) :=
    { carrier := homSpace X X
      zero_mem' := (homSpace X X).zero_mem
      add_mem' := (homSpace X X).add_mem
      one_mem' := identities X
      mul_mem' := fun left right => composition right left
      algebraMap_mem' := fun z => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (homSpace X X).smul_mem z (identities X) }
  have adjoint := dagger member
  let gram : endomorphism := ⟨fᴴ * f, composition member adjoint⟩
  have polyMem : Polynomial.aeval (fᴴ * f) p ∈ homSpace X X := by
    change Polynomial.aeval (gram : Matrix (index X) (index X) ℂ) p ∈ endomorphism
    rw [← Polynomial.aeval_subalgebra_coe]
    exact (Polynomial.aeval gram p).property
  exact ⟨p, composition adjoint polyMem, inverse⟩

end SymPlGH
