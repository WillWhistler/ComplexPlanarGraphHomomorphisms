module

public import SymPlGH.Problem.ComplexMatrixCharpolyAlgebraicity
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import SymPlGH.Util.SharedFacts
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Order.CauSeq.BigOperators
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
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# Coefficient fields for the classification

A `GoodField` is a subfield of `ℂ` closed under conjugation, containing `i`, closed under square
roots of nonnegative reals and containing the characteristic roots of its matrices. The two
instances are `ℂ` itself (`GoodField.top`) and the algebraic numbers (`GoodField.algebraic`). The
constructions of the classification are made with entries in a good field, so that algebraic data
give algebraic isometries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.Super

open Matrix Polynomial
open scoped BigOperators

/-- A good coefficient field. -/
structure GoodField where
  K : Subfield ℂ
  conj_mem : ∀ z ∈ K, star z ∈ K
  I_mem : Complex.I ∈ K
  sqrt_mem : ∀ r : ℝ, 0 ≤ r → (r : ℂ) ∈ K → ((Real.sqrt r : ℝ) : ℂ) ∈ K
  eig_mem : ∀ {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ), (∀ i j, M i j ∈ K) →
    ∀ z, M.charpoly.eval z = 0 → z ∈ K
  algClosed : IsAlgClosed K

attribute [instance] GoodField.algClosed

namespace GoodField

/-- `ℂ` itself. -/
def top : GoodField where
  K := ⊤
  conj_mem _ _ := Subfield.mem_top _
  I_mem := Subfield.mem_top _
  sqrt_mem _ _ _ := Subfield.mem_top _
  eig_mem _ _ _ _ := Subfield.mem_top _
  algClosed := IsAlgClosed.of_ringEquiv ℂ _ Subfield.topEquiv.symm

/-- The complex conjugate of an algebraic number is algebraic. -/
alias isAlgebraic_star := SymPlGH.Shared.isAlgebraic_star

/-- The algebraic numbers. -/
def algebraic : GoodField where
  K := (algebraicClosure ℚ ℂ).toSubfield
  conj_mem z hz := mem_algebraicClosure_iff.mpr (isAlgebraic_star (mem_algebraicClosure_iff.mp hz))
  I_mem := mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic
  sqrt_mem r hr hrK := by
    apply mem_algebraicClosure_iff.mpr
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    have : (((Real.sqrt r : ℝ) : ℂ)) ^ 2 = (r : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hr]
    rw [this]; exact mem_algebraicClosure_iff.mp hrK
  eig_mem {m} _ _ M hM z hz := by
    apply mem_algebraicClosure_iff.mpr
    let e := Fintype.equivFin m
    let M' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) ℂ := reindex e e M
    apply SymPlGH.Problem.complexCharpolyRoot_isAlgebraic M'
    · intro i j; exact mem_algebraicClosure_iff.mp (hM _ _)
    · rw [charpoly_reindex]; exact hz
  algClosed := by
    have hK : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := inferInstance
    exact hK.isAlgClosed

/-- A complex number lies in the field of algebraic numbers exactly when it is algebraic over `ℚ`. -/
theorem mem_algebraic_iff {z : ℂ} : z ∈ algebraic.K ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff

variable (F : GoodField)

/-- A good field is closed under complex conjugation. -/
theorem star_mem {z : ℂ} (h : z ∈ F.K) : star z ∈ F.K := F.conj_mem z h

/-- A good field contains every natural number. -/
theorem natCast_mem (k : ℕ) : (k : ℂ) ∈ F.K := by
  simp

end GoodField

/-- A matrix with entries in the good field. -/
def KMat (F : GoodField) {m n : Type} (X : Matrix m n ℂ) : Prop := ∀ i j, X i j ∈ F.K

/-- A vector with entries in the good field. -/
def KVec (F : GoodField) {m : Type} (v : m → ℂ) : Prop := ∀ i, v i ∈ F.K

namespace KMat

variable {F : GoodField} {l m n : Type} [Fintype m]

/-- A good field is closed under finite sums. -/
theorem sum_mem {ι : Type} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, f i ∈ F.K) : (∑ i ∈ s, f i) ∈ F.K :=
  F.K.sum_mem h

/-- The product of matrices with entries in a good field has entries in that field. -/
theorem mul {X : Matrix l m ℂ} {Y : Matrix m n ℂ} (hX : KMat F X) (hY : KMat F Y) : KMat F (X * Y) :=
  fun i j => by rw [Matrix.mul_apply]; exact F.K.sum_mem fun k _ => F.K.mul_mem (hX i k) (hY k j)

/-- The sum of matrices with entries in a good field has entries in that field. -/
theorem add {X Y : Matrix l n ℂ} (hX : KMat F X) (hY : KMat F Y) : KMat F (X + Y) :=
  fun i j => F.K.add_mem (hX i j) (hY i j)

/-- The difference of matrices with entries in a good field has entries in that field. -/
theorem sub {X Y : Matrix l n ℂ} (hX : KMat F X) (hY : KMat F Y) : KMat F (X - Y) :=
  fun i j => F.K.sub_mem (hX i j) (hY i j)

/-- Multiplying a matrix with entries in a good field by a scalar of the field gives a matrix with
    entries in the field. -/
theorem smul {X : Matrix l n ℂ} (hX : KMat F X) {c : ℂ} (hc : c ∈ F.K) : KMat F (c • X) :=
  fun i j => F.K.mul_mem hc (hX i j)

/-- The conjugate transpose of a matrix with entries in a good field has entries in that field. -/
theorem conjTranspose {X : Matrix l n ℂ} (hX : KMat F X) : KMat F Xᴴ :=
  fun i j => F.star_mem (hX j i)

/-- The identity matrix has entries in every good field. -/
theorem one [DecidableEq n] : KMat F (1 : Matrix n n ℂ) := fun i j => by
  rw [Matrix.one_apply]; split
  · exact F.K.one_mem
  · exact F.K.zero_mem

/-- The zero matrix has entries in every good field. -/
theorem zero : KMat F (0 : Matrix l n ℂ) := fun _ _ => F.K.zero_mem

/-- A finite sum of matrices with entries in a good field has entries in that field. -/
theorem sum {ι : Type} (s : Finset ι) (f : ι → Matrix l n ℂ) (h : ∀ i ∈ s, KMat F (f i)) :
    KMat F (∑ i ∈ s, f i) := fun a b => by
  rw [Matrix.sum_apply]; exact F.K.sum_mem fun i hi => h i hi a b

/-- Powers of a square matrix with entries in a good field have entries in that field. -/
theorem pow [DecidableEq m] {X : Matrix m m ℂ} (hX : KMat F X) (k : ℕ) : KMat F (X ^ k) := by
  induction k with
  | zero => simpa using (one : KMat F (1 : Matrix m m ℂ))
  | succ k ih => rw [pow_succ]; exact ih.mul hX

/-- Evaluating a polynomial with coefficients in a good field at a matrix with entries in that
    field gives a matrix with entries in the field. -/
theorem aeval [DecidableEq m] {X : Matrix m m ℂ} (hX : KMat F X) (p : ℂ[X]) (hp : ∀ k, p.coeff k ∈ F.K) :
    KMat F (aeval X p) := by
  rw [aeval_eq_sum_range]
  exact sum _ _ fun k _ => (hX.pow k).smul (hp k)

/-- A matrix with entries in a good field maps vectors with entries in the field to such vectors. -/
theorem mulVec {X : Matrix l m ℂ} {v : m → ℂ} (hX : KMat F X) (hv : KVec F v) : KVec F (X *ᵥ v) :=
  fun i => by rw [Matrix.mulVec, dotProduct]; exact F.K.sum_mem fun k _ => F.K.mul_mem (hX i k) (hv k)

end KMat

end SymPlGH.Algebra.Super
