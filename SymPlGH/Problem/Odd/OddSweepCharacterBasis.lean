module

public import SymPlGH.Problem.Odd.OddSweepMatrixReadout
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.DirectSum.AddChar
public import Mathlib.Algebra.Field.ModEq
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# The normalized character basis for a sweep

Character labels identify the sweep states with the dual of the
position group. Orthogonality gives the change of basis, and the
difference of consecutive labels records the phase translation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Matrix ComplexConjugate Classical

variable {X S : Type*} [Fintype X] [AddCommGroup X] [Fintype S]

def characterScale (S : Type*) [Fintype S] : ℂ :=
  ((Real.sqrt (Fintype.card S : ℝ) : ℂ))⁻¹

private theorem conjugate_characterScale (S : Type*) [Fintype S] :
    conj (characterScale S) = characterScale S := by
  rw [characterScale, ← Complex.ofReal_inv, Complex.conj_ofReal]

private theorem characterScale_mul_self (S : Type*) [Fintype S] :
    characterScale S * characterScale S = (Fintype.card S : ℂ)⁻¹ := by
  unfold characterScale
  rw [← pow_two, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

/-- The unnormalized inner product of two finite additive characters. -/
theorem addChar_sum_conj_mul (ψ χ : AddChar X ℂ) :
    (∑ x, conj (ψ x) * χ x) = if ψ = χ then (Fintype.card X : ℂ) else 0 := by
  calc
    _ = ∑ x, (χ - ψ) x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [AddChar.sub_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, mul_comm]
    _ = _ := by simpa only [sub_eq_zero, eq_comm] using AddChar.sum_eq_ite (χ - ψ)

/-- The columns are the labeled characters with unit Euclidean norm. -/
def normalizedCharacterMatrix (labels : S ≃ AddChar X ℂ) : Matrix X S ℂ :=
  fun x s => characterScale S * labels s x

/-- The normalized character matrix is an isometry. -/
theorem normalizedCharacterMatrix_conjTranspose_mul [DecidableEq S] (labels : S ≃ AddChar X ℂ) :
    (normalizedCharacterMatrix labels)ᴴ * normalizedCharacterMatrix labels = 1 := by
  have card : Fintype.card S = Fintype.card X :=
    (Fintype.card_congr labels).trans AddChar.card_eq
  have positive : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext u v
  rw [Matrix.mul_apply]
  have factor (x : X) :
      ((normalizedCharacterMatrix labels)ᴴ) u x * normalizedCharacterMatrix labels x v =
      (characterScale S * characterScale S) * (conj (labels u x) * labels v x) := by
    simp only [Matrix.conjTranspose_apply, Complex.star_def, normalizedCharacterMatrix,
      map_mul, conjugate_characterScale]
    ring
  simp only [factor, ← Finset.mul_sum, addChar_sum_conj_mul, labels.injective.eq_iff,
    characterScale_mul_self, card, Matrix.one_apply]
  split_ifs <;> simp [positive]

/-- Each column entry has squared modulus the reciprocal of the
number of states. -/
theorem normalizedCharacterMatrix_flat (labels : S ≃ AddChar X ℂ) (x : X) (s : S) :
    normalizedCharacterMatrix labels x s * conj (normalizedCharacterMatrix labels x s) =
      (Fintype.card S : ℂ)⁻¹ := by
  simp only [normalizedCharacterMatrix, map_mul, conjugate_characterScale]
  calc
    _ = (characterScale S * characterScale S) * (labels s x * conj (labels s x)) := by ring
    _ = _ := by rw [characterScale_mul_self, Complex.mul_conj', (labels s).norm_apply]; norm_num

/-- The position-dependent phase is the original sweep weight
times the character of the change of label. -/
theorem normalizedCharacterMatrix_phase (labels : S ≃ AddChar X ℂ)
    (step : S → S) (weight : S → ℂ) (x : X) (s : S) :
    (Fintype.card S : ℂ) *
      (normalizedCharacterMatrix labels x (step s) * conj (normalizedCharacterMatrix labels x s) * weight s) =
      (labels (step s) - labels s) x * weight s := by
  let _ : Nonempty S := ⟨s⟩
  have count : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [normalizedCharacterMatrix, map_mul, conjugate_characterScale, AddChar.sub_apply,
    AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  calc
    _ = ((Fintype.card S : ℂ) * (characterScale S * characterScale S)) *
        ((labels (step s) x * conj (labels s x)) * weight s) := by ring
    _ = _ := by rw [characterScale_mul_self, mul_inv_cancel₀ count, one_mul]

end SymPlGH.TwoSorted
