module

public import SymPlGH.Literature.NeutralReconstructionPolar
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Lagrange
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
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
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# Positive square roots in finite dagger Hom spaces

Interpolate the square root on the combined spectra of two finite
matrices. Evaluation of the same polynomial at both ends gives the
rectangular intertwining law. Evaluation in the endomorphism algebra
keeps the square root in the original Hom space.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NeutralReconstruction

open CategoryTheory
open scoped Classical ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

private theorem matrix_sqrt_eq_aeval {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.PosSemidef) (p : Polynomial ℂ)
    (values : ∀ i : I, p.eval (hA.isHermitian.eigenvalues i : ℂ) = (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) :
    CFC.sqrt A = Polynomial.aeval A p := by
  let H := hA.isHermitian
  let U := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) H.eigenvectorUnitary
  let eigenvalues (i : I) : ℂ := H.eigenvalues i
  have desc : A = U (Matrix.diagonal eigenvalues) := H.spectral_theorem
  have diagonal : Polynomial.aeval (Matrix.diagonal eigenvalues) p =
      Matrix.diagonal (fun i => p.eval (eigenvalues i)) := by
    have h := Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom (n := I) (α := ℂ) ℂ) eigenvalues p
    change Polynomial.aeval (Matrix.diagonal eigenvalues) p =
      Matrix.diagonal (Polynomial.aeval eigenvalues p) at h
    rw [h, Polynomial.aeval_pi_apply]
    rfl
  calc
    CFC.sqrt A = U (Matrix.diagonal (fun i => (Real.sqrt (H.eigenvalues i) : ℂ))) := by
      rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A hA.nonneg, H.cfc_eq]
      apply congrArg (fun v : I → ℂ => U (Matrix.diagonal v))
      funext i
      simp only [Function.comp_apply, Real.coe_sqrt, Real.coe_toNNReal', max_eq_left (hA.eigenvalues_nonneg i)]
      rfl
    _ = Polynomial.aeval (U (Matrix.diagonal eigenvalues)) p := by
      rw [Polynomial.aeval_algHom_apply, diagonal]
      exact congrArg (fun v : I → ℂ => U (Matrix.diagonal v)) (funext fun i => (values i).symm)
    _ = Polynomial.aeval A p := by rw [← desc]

/-- One polynomial evaluates to both positive square roots. -/
theorem exists_commonMatrixSqrtPolynomial {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ p : Polynomial ℂ, CFC.sqrt A = Polynomial.aeval A p ∧ CFC.sqrt B = Polynomial.aeval B p := by
  let eigA (i : I) : ℂ := hA.isHermitian.eigenvalues i
  let eigB (j : J) : ℂ := hB.isHermitian.eigenvalues j
  let nodes := Finset.univ.image eigA ∪ Finset.univ.image eigB
  let p := Lagrange.interpolate nodes id (fun z : ℂ => (Real.sqrt z.re : ℂ))
  have eval (z : ℂ) (hz : z ∈ nodes) : p.eval z = (Real.sqrt z.re : ℂ) :=
    Lagrange.eval_interpolate_at_node (v := id) (r := fun z : ℂ => (Real.sqrt z.re : ℂ))
      Function.injective_id.injOn hz
  refine ⟨p, matrix_sqrt_eq_aeval A hA p (fun i => ?_), matrix_sqrt_eq_aeval B hB p (fun j => ?_)⟩
  · simpa only [eigA, Complex.ofReal_re] using
      eval (eigA i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · simpa only [eigB, Complex.ofReal_re] using
      eval (eigB j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

private theorem matrix_aeval_intertwine {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (f : Matrix J I ℂ) (h : f * A = B * f) (p : Polynomial ℂ) :
    f * Polynomial.aeval A p = Polynomial.aeval B p * f := by
  have power (n : ℕ) : f * A ^ n = B ^ n * f := by
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
    | succ n ih =>
      rw [pow_succ A, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← pow_succ]
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Matrix.mul_add, Matrix.add_mul, ha, hb]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def, Matrix.mul_smul, Matrix.smul_mul, power]

/-- Positive square roots intertwine every rectangular arrow intertwining their arguments. -/
theorem matrix_sqrt_intertwine {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (f : Matrix J I ℂ) (h : f * A = B * f) :
    f * CFC.sqrt A = CFC.sqrt B * f := by
  obtain ⟨p, ha, hb⟩ := exists_commonMatrixSqrtPolynomial hA hB
  rw [ha, hb, matrix_aeval_intertwine f h]

namespace SquareRootCalculus

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] (d : ComplexDagger C)
variable (index : C → Type w) [∀ X, Fintype (index X)] [∀ X, DecidableEq (index X)]
variable (read : ∀ X Y, (X ⟶ Y) →ₗ[ℂ] Matrix (index Y) (index X) ℂ)
variable (readId : ∀ X, read X X (𝟙 X) = 1)
variable (readComp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), read X Z (f ≫ g) = read Y Z g * read X Y f)
variable (readAdjoint : ∀ {X Y : C} (f : X ⟶ Y), read Y X (d.adjoint f) = (read X Y f)ᴴ)
variable (injective : ∀ X Y, Function.Injective (read X Y))

private def endRead (X : C) : End X →ₐ[ℂ] Matrix (index X) (index X) ℂ where
  toFun a := read X X a.asHom
  map_one' := readId X
  map_mul' a b := readComp b.asHom a.asHom
  map_zero' := map_zero _
  map_add' a b := by
    change read X X (a.asHom + b.asHom) = _
    rw [map_add]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change read X X (z • 𝟙 X) = z • 1
    rw [map_smul, readId]

include readId readComp in
theorem exists_read_sqrt {X : C} {a : X ⟶ X} (h : (read X X a).PosSemidef) :
    ∃ b : X ⟶ X, read X X b = CFC.sqrt (read X X a) := by
  obtain ⟨p, hp, _⟩ := exists_commonMatrixSqrtPolynomial h h
  refine ⟨(Polynomial.aeval (End.of a) p).asHom, ?_⟩
  change endRead (index := index) (read := read) (readId := readId) (readComp := readComp)
    X (Polynomial.aeval (End.of a) p) = _
  rw [← Polynomial.aeval_algHom_apply]
  exact hp.symm

include readComp readAdjoint in
omit [(X : C) → DecidableEq (index X)] in
theorem read_gram_posSemidef {X Y : C} (f : X ⟶ Y) :
    (read Y Y (d.adjoint f ≫ f)).PosSemidef := by
  rw [readComp, readAdjoint]
  exact Matrix.posSemidef_self_mul_conjTranspose _

include readComp readAdjoint in
omit [(X : C) → DecidableEq (index X)] in
theorem read_positive {X : C} {a : X ⟶ X} (h : Positive d a) :
    (read X X a).PosSemidef := by
  obtain ⟨b, rfl⟩ := h
  exact read_gram_posSemidef d index read readComp readAdjoint b

include readId readComp readAdjoint injective in
theorem positive_of_read {X : C} {a : X ⟶ X} (h : (read X X a).PosSemidef) : Positive d a := by
  obtain ⟨b, hb⟩ := exists_read_sqrt index read readId readComp h
  refine ⟨b, injective X X ?_⟩
  rw [readComp, readAdjoint, hb, ← Matrix.star_eq_conjTranspose,
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (read X X a))).star_eq, CFC.sqrt_mul_sqrt_self _ h.nonneg]

def matrixRoot {X : C} {a : X ⟶ X} (h : Positive d a) : X ⟶ X :=
  (exists_read_sqrt index read readId readComp (read_positive d index read readComp readAdjoint h)).choose

theorem matrixRoot_read {X : C} {a : X ⟶ X} (h : Positive d a) :
    read X X (matrixRoot d index read readId readComp readAdjoint h) = CFC.sqrt (read X X a) :=
  (exists_read_sqrt index read readId readComp (read_positive d index read readComp readAdjoint h)).choose_spec

/-- Any faithful finite matrix read that preserves linear operations, composition and adjoint
supplies the positive functional calculus used in the unitarization theorem. -/
def ofMatrixRead : SquareRootCalculus d where
  gram f := positive_of_read d index read readId readComp readAdjoint injective
    (read_gram_posSemidef d index read readComp readAdjoint f)
  root := matrixRoot d index read readId readComp readAdjoint
  positive h := positive_of_read d index read readId readComp readAdjoint injective (by
    rw [matrixRoot_read]; exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))
  square h := by
    apply injective
    rw [readComp, matrixRoot_read, CFC.sqrt_mul_sqrt_self _
      (read_positive d index read readComp readAdjoint h).nonneg]
  unique ha hb eq := by
    apply injective
    rw [matrixRoot_read]
    apply CFC.sqrt_unique _ (read_positive d index read readComp readAdjoint hb).nonneg
    rw [← readComp, eq]
  intertwine ha hb f h := by
    apply injective
    rw [readComp, readComp, matrixRoot_read, matrixRoot_read]
    apply matrix_sqrt_intertwine (read_positive d index read readComp readAdjoint ha)
      (read_positive d index read readComp readAdjoint hb)
    simpa only [readComp] using congrArg (read _ _) h

end SquareRootCalculus

end SymPlGH.NeutralReconstruction
