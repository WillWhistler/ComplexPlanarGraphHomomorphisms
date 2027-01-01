module

public import SymPlGH.Core.AlgebraicHermitianNormalization
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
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
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# Algebraic orthonormal coordinates of a letter

See Theorem 14.1. The range projection of a letter is the
table of a placed projector divided by a field scale, so its entries are algebraic. Its range
then has an orthonormal basis with algebraic coordinates: choose independent columns of the
projection spanning its range and orthonormalize them over the field of algebraic numbers,
which is algebraically closed and closed under conjugation (`exists_algebraicOrthonormalColumns`).

* `exists_algebraicRangeChart`: an isometry `J` whose range projection `J Jᴴ` has algebraic
  entries has an isometry `J'` with the same range projection and algebraic entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open Matrix
open scoped Matrix BigOperators

/-- Complex conjugation on the algebraic numbers. -/
def algebraicConj : algebraicClosure ℚ ℂ →+* algebraicClosure ℚ ℂ where
  toFun z := ⟨star (z : ℂ), mem_algebraicClosure_iff.2
    ((mem_algebraicClosure_iff.1 z.2).algHom (starRingEnd ℂ).toRatAlgHom)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

/-- The algebraic numbers inside the complex numbers. -/
def algebraicValue : algebraicClosure ℚ ℂ →+* ℂ where
  toFun z := (z : ℂ)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The value of the algebraic conjugate is the conjugate of the value. -/
theorem algebraicConj_read (z : algebraicClosure ℚ ℂ) :
    algebraicValue (algebraicConj z) = star (algebraicValue z) := rfl

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-- **Algebraic orthonormal coordinates of a range** (Theorem 14.1): an isometry `J` whose range
projection has algebraic entries has an isometry with the same range projection and algebraic
entries. -/
theorem exists_algebraicRangeChart (J : Matrix ι X ℂ) (iso : Jᴴ * J = 1)
    (alg : ∀ y z, IsAlgebraic ℚ ((J * Jᴴ) y z)) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (J' : Matrix ι S ℂ),
      J'ᴴ * J' = 1 ∧ J' * J'ᴴ = J * Jᴴ ∧ ∀ y s, IsAlgebraic ℚ (J' y s) := by
  classical
  set Pr := J * Jᴴ with hPr
  have idem : Pr * Pr = Pr := by
    rw [hPr, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, iso, Matrix.one_mul]
  have herm : Prᴴ = Pr := by
    rw [hPr, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let col : ι → (ι → ℂ) := fun z y => Pr y z
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range col)
  have bfin : b.Finite := (Set.finite_range col).subset hb
  let _ : Fintype b := bfin.fintype
  have algb : ∀ v ∈ b, ∀ y, IsAlgebraic ℚ (v y) := by
    intro v hv y
    obtain ⟨z, rfl⟩ := hb hv
    exact alg y z
  have hK : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := inferInstance
  have : IsAlgClosed (algebraicClosure ℚ ℂ) := hK.isAlgClosed
  let e : algebraicClosure ℚ ℂ →+* ℂ := algebraicValue
  let A : Matrix ι b (algebraicClosure ℚ ℂ) := fun y s => ⟨(s : ι → ℂ) y, mem_algebraicClosure_iff.2 (algb s s.2 y)⟩
  have Amap : A.map e = Matrix.of fun (y : ι) (s : b) => (s : ι → ℂ) y := rfl
  have mulVecA : ∀ c : b → ℂ, (A.map e).mulVec c = ∑ s, c s • (s : ι → ℂ) := by
    intro c
    funext y
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have independent : Function.Injective (A.map e).mulVec := by
    intro c c' h
    have zero : ∑ s, (c - c') s • (s : ι → ℂ) = 0 := by
      rw [← mulVecA, Matrix.mulVec_sub, h, sub_self]
    have all := (Fintype.linearIndependent_iff.1 hli) (c - c') zero
    funext s
    exact sub_eq_zero.1 (all s)
  obtain ⟨T, hT⟩ := SymPlGH.exists_algebraicOrthonormalColumns A e algebraicConj algebraicConj_read independent
  set J' := (A * (T : Matrix b b (algebraicClosure ℚ ℂ))).map e with hJ'
  refine ⟨b, inferInstance, inferInstance, J', hT, ?_, fun y s => ?_⟩
  · have PrA : Pr * A.map e = A.map e := by
      ext y s
      obtain ⟨z, hz⟩ := hb s.2
      have hs : ∀ w, (A.map e) w s = Pr w z := fun w => by
        change (s : ι → ℂ) w = _
        exact (congrFun hz w).symm
      rw [Matrix.mul_apply, hs y]
      simp only [hs]
      rw [← Matrix.mul_apply, idem]
    have PrJ' : Pr * J' = J' := by
      rw [hJ', Matrix.map_mul, ← Matrix.mul_assoc, PrA]
    have Aback : A.map e = J' * ((↑T⁻¹ : Matrix b b (algebraicClosure ℚ ℂ))).map e := by
      rw [hJ', ← Matrix.map_mul, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.mul_one]
    have colIn : ∀ z, ∃ c : b → ℂ, (A.map e).mulVec c = col z := by
      intro z
      have mem : col z ∈ Submodule.span ℂ (Set.range fun s : b => (s : ι → ℂ)) := by
        rw [Subtype.range_coe, hspan]
        exact Submodule.subset_span ⟨z, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 mem
      exact ⟨c, by rw [mulVecA, hc]⟩
    have QPr : J' * J'ᴴ * Pr = Pr := by
      ext y z
      obtain ⟨c, hc⟩ := colIn z
      have colz : ∀ w, Pr w z = (A.map e).mulVec c w := fun w => (congrFun hc w).symm
      rw [Matrix.mul_apply]
      simp only [colz]
      change (J' * J'ᴴ).mulVec ((A.map e).mulVec c) y = _
      rw [Aback, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc J'ᴴ, hT, Matrix.one_mul]
    calc J' * J'ᴴ = (J' * J'ᴴ)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = (Pr * (J' * J'ᴴ))ᴴ := by rw [← Matrix.mul_assoc, PrJ']
      _ = J' * J'ᴴ * Pr := by
          rw [Matrix.conjTranspose_mul, herm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Pr := QPr
  · exact mem_algebraicClosure_iff.1 ((A * (T : Matrix b b (algebraicClosure ℚ ℂ))) y s).2

end SymPlGH.Record.Direct
