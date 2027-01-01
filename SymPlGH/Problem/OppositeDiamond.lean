module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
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
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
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
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# The opposite-shore diamond return

The entries sum over the two internal colours. Each internal pair
contributes a rank-one matrix on the opposite shore. The Hadamard
unit laws read the diagonal and the Hadamard row orthogonality reads
the capped row sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Matrix ComplexOrder MatrixOrder

variable {C : Type} [Fintype C]

def diamondPair (H : Matrix C C ℂ) (a b : C) : C → ℂ :=
  fun j => H a j * star (H b j)

/-- The matrix realized by the two internal colours and four cross edges. -/
def oppositeDiamond (H : Matrix C C ℂ) (S : Matrix C C ℝ) : Matrix C C ℂ :=
  ∑ a, ∑ b, (S a b : ℂ) • Matrix.vecMulVec (diamondPair H a b) (star (diamondPair H a b))

/-- The opposite diamond of `H` and `S` has entry `∑_{a, b} S(a, b) · H(a, j) conj(H(b, j)) ·
    conj(H(a, l) conj(H(b, l)))` at `(j, l)`. -/
theorem oppositeDiamond_apply (H : Matrix C C ℂ) (S : Matrix C C ℝ) (j l : C) :
    oppositeDiamond H S j l =
      ∑ a, ∑ b, (S a b : ℂ) * (H a j * star (H b j)) *
        star (H a l * star (H b l)) := by
  simp [oppositeDiamond, diamondPair, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, mul_assoc]

/-- Nonnegative coefficients make the diamond a sum of PSD rank-one matrices. -/
theorem oppositeDiamond_posSemidef (H : Matrix C C ℂ) (S : Matrix C C ℝ)
    (nonnegative : ∀ a b, 0 ≤ S a b) : (oppositeDiamond H S).PosSemidef := by
  unfold oppositeDiamond
  refine Matrix.posSemidef_sum _ (fun a _ => Matrix.posSemidef_sum _ (fun b _ => ?_))
  exact (Matrix.posSemidef_vecMulVec_self_star (diamondPair H a b)).smul
    (Complex.zero_le_real.mpr (nonnegative a b))

variable [DecidableEq C]

/-- Every diagonal entry is the sum of all entries of the inserted return. -/
theorem oppositeDiamond_diagonal (H : Matrix C C ℂ) (S : Matrix C C ℝ)
    (hadamard : H.IsHadamard) (j : C) :
    oppositeDiamond H S j j = ∑ a, ∑ b, (S a b : ℂ) := by
  rw [oppositeDiamond_apply]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  have ha := Unitary.mul_star_self_of_mem (hadamard.apply_mem a j)
  have hb := Unitary.mul_star_self_of_mem (hadamard.apply_mem b j)
  simp only [star_mul, star_star]
  calc
    (S a b : ℂ) * (H a j * star (H b j)) * (H b j * star (H a j)) =
        (S a b : ℂ) * ((H a j * star (H a j)) * (H b j * star (H b j))) := by ring
    _ = _ := by rw [ha, hb, mul_one, mul_one]

/-- Every capped row has the same sum, equal to the shore order times
the trace of the original return. -/
theorem oppositeDiamond_rowSum (H : Matrix C C ℂ) (S : Matrix C C ℝ)
    (hadamard : H.IsHadamard) (j : C) :
    (∑ l, oppositeDiamond H S j l) = (Fintype.card C : ℂ) * ∑ a, (S a a : ℂ) := by
  simp only [oppositeDiamond_apply]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, star_mul, star_star]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have orthogonal (b : C) :
      (∑ l, H b l * star (H a l)) = (Fintype.card C : ℂ) * (if b = a then 1 else 0) := by
    have h := congrArg (fun X : Matrix C C ℂ => X b a) hadamard.mul_conjTranspose
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] using h
  simp_rw [orthogonal]
  rw [Finset.sum_eq_single a]
  · have unit : H a j * (starRingEnd ℂ) (H a j) = 1 :=
      Unitary.mul_star_self_of_mem (hadamard.apply_mem a j)
    simp [unit, mul_comm]
  · intro b _ h
    simp [h]
  · simp

/-- The complexification of a real positive semidefinite matrix is positive semidefinite. -/
theorem complexification_posSemidef (S : Matrix C C ℝ) (hS : S.PosSemidef) :
    (S.map Complex.ofRealHom).PosSemidef := by
  let B := CFC.sqrt S
  have hB : Bᴴ * B = S := by
    have positive : 0 ≤ B := CFC.sqrt_nonneg S
    rw [(Matrix.nonneg_iff_posSemidef.mp positive).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self S hS.nonneg
  let U : Matrix C C ℂ := B.map Complex.ofRealHom
  have ht : Uᴴ = Bᴴ.map Complex.ofRealHom := by
    ext i j
    simp [U, Matrix.conjTranspose_apply]
  have hprod : Uᴴ * U = S.map Complex.ofRealHom := by
    rw [ht]
    change Bᴴ.map Complex.ofRealHom * B.map Complex.ofRealHom = _
    rw [← Matrix.map_mul, hB]
  rw [← hprod]
  exact Matrix.posSemidef_conjTranspose_mul_self U

omit [DecidableEq C] in
/-- The same entry is the quadratic form of the inserted return
at the vector of conjugate column products. -/
theorem oppositeDiamond_eq_dotProduct_mulVec
    (H : Matrix C C ℂ) (S : Matrix C C ℝ) (j l : C) :
    let z (a : C) := star (H a j) * H a l
    oppositeDiamond H S j l = star z ⬝ᵥ ((S.map Complex.ofRealHom) *ᵥ z) := by
  dsimp only
  rw [oppositeDiamond_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.map_apply,
    Pi.star_apply, star_mul, star_star]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [show Complex.ofRealHom (S a b) = (S a b : ℂ) from rfl]
  ring

/-- Every diamond entry of a PSD return is a nonnegative real number. -/
theorem oppositeDiamond_entry_nonnegative
    (H : Matrix C C ℂ) (S : Matrix C C ℝ) (positive : S.PosSemidef) (j l : C) :
    0 ≤ oppositeDiamond H S j l := by
  rw [oppositeDiamond_eq_dotProduct_mulVec]
  exact (complexification_posSemidef S positive).dotProduct_mulVec_nonneg _

/-- The real tensor of the opposite-shore diamond. -/
def realOppositeDiamond (H : Matrix C C ℂ) (S : Matrix C C ℝ) : Matrix C C ℝ :=
  fun j l => (oppositeDiamond H S j l).re

/-- The real opposite diamond of a positive semidefinite matrix has nonnegative entries. -/
theorem realOppositeDiamond_nonnegative
    (H : Matrix C C ℂ) (S : Matrix C C ℝ) (positive : S.PosSemidef) (j l : C) :
    0 ≤ realOppositeDiamond H S j l :=
  (Complex.le_def.mp (oppositeDiamond_entry_nonnegative H S positive j l)).1

/-- A zero entry of the real diamond is exactly a column product
in the kernel of the inserted return. -/
theorem realOppositeDiamond_eq_zero_iff_mulVec
    (H : Matrix C C ℂ) (S : Matrix C C ℝ) (positive : S.PosSemidef) (j l : C) :
    realOppositeDiamond H S j l = 0 ↔
      (S.map Complex.ofRealHom) *ᵥ (fun a => star (H a j) * H a l) = 0 := by
  have real : ((realOppositeDiamond H S j l : ℝ) : ℂ) = oppositeDiamond H S j l :=
    (Complex.eq_re_of_ofReal_le (r := 0) (by
      rw [Complex.ofReal_zero]
      exact oppositeDiamond_entry_nonnegative H S positive j l)).symm
  rw [← Complex.ofReal_eq_zero, real, oppositeDiamond_eq_dotProduct_mulVec]
  exact (complexification_posSemidef S positive).dotProduct_mulVec_zero_iff

/-- The real opposite diamond is PSD when the inserted return is PSD
and entrywise nonnegative. -/
theorem realOppositeDiamond_posSemidef (H : Matrix C C ℂ) (S : Matrix C C ℝ)
    (positive : S.PosSemidef) (nonnegative : ∀ a b, 0 ≤ S a b) :
    (realOppositeDiamond H S).PosSemidef := by
  have cast (j l : C) : ((realOppositeDiamond H S j l : ℝ) : ℂ) =
      oppositeDiamond H S j l :=
    (Complex.eq_re_of_ofReal_le (r := 0) (by
      rw [Complex.ofReal_zero]
      exact oppositeDiamond_entry_nonnegative H S positive j l)).symm
  have h := oppositeDiamond_posSemidef H S nonnegative
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro j l
    have symmetry := h.isHermitian.apply j l
    rw [← cast j l, ← cast l j] at symmetry
    exact Complex.ofReal_injective (by simpa using symmetry)
  · intro x
    have nonnegativeComplex := h.dotProduct_mulVec_nonneg (fun j => (x j : ℂ))
    have same :
        (((star x ⬝ᵥ (realOppositeDiamond H S *ᵥ x)) : ℝ) : ℂ) =
          star (fun j => (x j : ℂ)) ⬝ᵥ (oppositeDiamond H S *ᵥ fun j => (x j : ℂ)) := by
      simp [dotProduct, Matrix.mulVec, cast]
    exact Complex.zero_le_real.mp (same ▸ nonnegativeComplex)

/-- For a Hadamard matrix `H`, every diagonal entry of the real opposite diamond is the sum of all
    entries of `S`. -/
theorem realOppositeDiamond_diagonal (H : Matrix C C ℂ) (S : Matrix C C ℝ)
    (hadamard : H.IsHadamard) (j : C) :
    realOppositeDiamond H S j j = ∑ a, ∑ b, S a b := by
  have h := congrArg Complex.re (oppositeDiamond_diagonal H S hadamard j)
  simpa [realOppositeDiamond] using h

/-- For a Hadamard matrix `H`, every row of the real opposite diamond sums to `|C|` times the trace
    of `S`. -/
theorem realOppositeDiamond_rowSum (H : Matrix C C ℂ) (S : Matrix C C ℝ)
    (hadamard : H.IsHadamard) (j : C) :
    (∑ l, realOppositeDiamond H S j l) = (Fintype.card C : ℝ) * Matrix.trace S := by
  have h := congrArg Complex.re (oppositeDiamond_rowSum H S hadamard j)
  simpa [realOppositeDiamond, Complex.mul_re, Matrix.trace, Matrix.diag] using h

end SymPlGH.TwoSorted
