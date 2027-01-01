module

public import SymPlGH.Problem.Balanced.BalancedMaskedCorrelations
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Batteries.Data.List.Count
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# The Schur compression bound for masked correlations

Compress the Kronecker product to the equal-pair subspace.
The two unitary correlation factors therefore give an operator
of norm at most one for each marked column.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix Matrix.Norms.L2Operator Kronecker BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

private def equalPairInsertion : Matrix (I × I) I ℂ :=
  Matrix.of fun p i => if p = (i,i) then 1 else 0

private theorem mul_equalPairInsertion {J : Type} (A : Matrix J (I × I) ℂ) (x : J) (j : I) :
    ((A * equalPairInsertion (I := I)) : Matrix J I ℂ) x j = A x (j,j) := by
  simp [Matrix.mul_apply,equalPairInsertion,mul_ite]

private theorem adjoint_equalPairInsertion_mul {J : Type} (A : Matrix (I × I) J ℂ) (i : I) (y : J) :
    (((equalPairInsertion (I := I))ᴴ * A) : Matrix I J ℂ) i y = A (i,i) y := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,equalPairInsertion,ite_mul]

private theorem equalPairInsertion_isometry :
    (equalPairInsertion (I := I))ᴴ * equalPairInsertion (I := I) = (1 : Matrix I I ℂ) := by
  ext i j
  rw [adjoint_equalPairInsertion_mul]
  simp [equalPairInsertion,Matrix.one_apply]

/-- The Schur product of two unitaries is a contraction for
the Euclidean operator norm. -/
theorem norm_hadamard_le_one_of_unitary [Nonempty I] (A B : Matrix I I ℂ)
    (a : A ∈ unitary (Matrix I I ℂ)) (b : B ∈ unitary (Matrix I I ℂ)) :
    ‖A ⊙ B‖ ≤ 1 := by
  let V := equalPairInsertion (I := I)
  let U := A ⊗ₖ B
  have member : U ∈ unitary (Matrix (I × I) (I × I) ℂ) := Matrix.kronecker_mem_unitary a b
  have normU : ‖U‖ = 1 := CStarRing.norm_coe_unitary ⟨U,member⟩
  have normV : ‖V‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self V
    rw [equalPairInsertion_isometry,norm_one] at h
    nlinarith [norm_nonneg V]
  have normAdjoint : ‖Vᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose V).le.trans normV
  have compression : A ⊙ B = Vᴴ * (U * V) := by
    ext i j
    rw [adjoint_equalPairInsertion_mul,mul_equalPairInsertion]
    rfl
  rw [compression]
  calc
    _ ≤ ‖Vᴴ‖ * ‖U * V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Vᴴ‖ * (‖U‖ * ‖V‖) := mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 := by
      rw [normU,one_mul]
      calc
        _ ≤ 1 * ‖V‖ := mul_le_mul_of_nonneg_right normAdjoint (norm_nonneg _)
        _ ≤ _ := by simpa using normV

/-- Adding the marked contractions bounds the full operator by
the number of active columns. -/
theorem maskedCorrelation_norm_le (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (a b : I) : ‖maskedCorrelation H S a b‖ ≤ (S.card : ℝ) := by
  let _ : Nonempty I := ⟨a⟩
  let term (s : S) := balancedCorrelationMatrix H s.val a ⊙
    (balancedCorrelationMatrix H s.val b).map (starRingEnd ℂ)
  have form : maskedCorrelation H S a b = ∑ s : S, term s := by
    ext i j
    simp [term,maskedCorrelation,balancedCorrelationMatrix,Matrix.hadamard,Matrix.sum_apply]
  have unit (s : S) (t : I) : balancedCorrelationMatrix H s.val t ∈ unitary (Matrix I I ℂ) :=
    Matrix.mem_unitaryGroup_iff.mpr (balancedCorrelationMatrix_mul_adjoint H hadamard s.val t)
  have bound (s : S) : ‖term s‖ ≤ 1 :=
    norm_hadamard_le_one_of_unitary _ _ (unit s a)
      (Matrix.map_star_mem_unitaryGroup_iff.mpr (unit s b))
  rw [form]
  calc
    _ ≤ ∑ s : S, ‖term s‖ := norm_sum_le _ _
    _ ≤ ∑ _ : S, (1 : ℝ) := Finset.sum_le_sum (fun s _ => bound s)
    _ = _ := by simp

end SymPlGH.TwoSorted
