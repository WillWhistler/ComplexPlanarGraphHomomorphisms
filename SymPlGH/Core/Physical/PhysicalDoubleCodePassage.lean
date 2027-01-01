module

public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening
public import SymPlGH.Core.ProbeCompressionFaithful
public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# Two paired carriers in the original four-site order

The exchange of two ordered pairs has a middle crossing on either
side of two parallel crossings. Compressing its two pairs by the same
inclusion gives the restricted passage in the smaller chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-- Regroup the old ordered sites to isolate the two middle sites. -/
def middlePairOrder (V : Type*) : ((V × V) × (V × V)) ≃ V × ((V × V) × V) where
  toFun p := (p.1.1, ((p.1.2, p.2.1), p.2.2))
  invFun p := ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Act only on the middle sites of the two ordered pairs. -/
def middlePairPassage (T : Matrix (V × V) (V × V) ℂ) :
    Matrix ((V × V) × (V × V)) ((V × V) × (V × V)) ℂ :=
  ((1 : Matrix V V ℂ) ⊗ₖ (T ⊗ₖ (1 : Matrix V V ℂ))).submatrix
    (middlePairOrder V) (middlePairOrder V)

omit [Fintype V] in
/-- The middle pair passage at `((a, b), (c, d))` and `((i, j), (k, l))` is `T (b, c) (j, k)` when
    `a = i` and `d = l`, and zero otherwise. -/
theorem middlePairPassage_apply (T : Matrix (V × V) (V × V) ℂ)
    (a b c d i j k l : V) :
    middlePairPassage T ((a, b), (c, d)) ((i, j), (k, l)) =
      if a = i ∧ d = l then T (b, c) (j, k) else 0 := by
  simp only [middlePairPassage, Matrix.submatrix_apply, Matrix.kronecker_apply,
    middlePairOrder, Equiv.coe_fn_mk, Matrix.one_apply]
  by_cases first : a = i <;> by_cases last : d = l <;> simp [first, last]

/-- The paired cable crosses the two middle sites, the two disjoint
pairs, then the two middle sites, in the original pair order. -/
theorem successivePairPassage_eq_middleParallelMiddle
    (T : Matrix (V × V) (V × V) ℂ) :
    let D := successiveCablePassage T T
    successiveCarrierPassage D D =
      middlePairPassage T * ((T ⊗ₖ T) * middlePairPassage T) := by
  intro D
  have inner (x y z w i j k l : V) :
      ((T ⊗ₖ T) * middlePairPassage T) ((x, y), (z, w)) ((i, j), (k, l)) =
        ∑ p : V, ∑ q : V, (T (x, y) (i, p) * T (z, w) (q, l)) * T (p, q) (j, k) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
      middlePairPassage_apply, mul_ite, mul_zero]
    simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const_zero, Finset.sum_ite_irrel]
  have outer (a b c d i j k l : V) :
      (middlePairPassage T * ((T ⊗ₖ T) * middlePairPassage T)) ((a, b), (c, d)) ((i, j), (k, l)) =
        ∑ x : V, ∑ y : V, T (b, c) (x, y) *
          (∑ p : V, ∑ q : V, (T (a, x) (i, p) * T (y, d) (q, l)) * T (p, q) (j, k)) := by
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, middlePairPassage_apply, ite_mul,
      zero_mul, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.sum_const_zero, inner]
  ext ⟨⟨a, b⟩, c, d⟩ ⟨⟨i, j⟩, k, l⟩
  rw [outer, successiveCarrierPassage_apply]
  change (∑ h : V × V, (∑ x : V, T (a, h.1) (i, x) * T (x, h.2) (j, k)) *
    (∑ y : V, T (b, c) (h.1, y) * T (y, d) (h.2, l))) = _
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  let term (y p q : V) :=
    (T (a, x) (i, p) * T (p, q) (j, k)) * (T (b, c) (x, y) * T (y, d) (q, l))
  calc
    _ = ∑ y : V, ∑ q : V, ∑ p : V, term y p q := Finset.sum_comm
    _ = ∑ y : V, ∑ p : V, ∑ q : V, term y p q := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_congr rfl (fun q _ => by dsimp only [term]; ac_rfl)

/-- Cabling the inclusion and compressing both pairs gives the
restricted passage. The read only needs the inclusion slide. -/
theorem pairedPassage_compress
    (T : Matrix (V × V) (V × V) ℂ) (C : Matrix (V × A) (A × V) ℂ)
    (B : Matrix (V × V) A ℂ) (iso : Bᴴ * B = 1)
    (inclusion : MatrixPassNatural C (successiveCablePassage T T) B) :
    let D := successiveCablePassage T T
    (B ⊗ₖ B)ᴴ * successiveCarrierPassage D D * (B ⊗ₖ B) =
      restrictProbePassage B (successiveCarrierPassage C C) := by
  intro D
  let H := successiveCarrierPassage C C
  let U := successiveCarrierPassage D D
  let I₀ := (1 : Matrix (V × V) (V × V) ℂ)
  let I₁ := (1 : Matrix A A ℂ)
  have slide : U * (B ⊗ₖ I₀) = (I₀ ⊗ₖ B) * H := inclusion.successiveCarrier inclusion
  have lift : B ⊗ₖ B = (B ⊗ₖ I₀) * (I₁ ⊗ₖ B) := by
    simp [I₀, I₁, ← Matrix.mul_kronecker_mul]
  have cap : (B ⊗ₖ B)ᴴ * (I₀ ⊗ₖ B) = Bᴴ ⊗ₖ I₁ := by
    simp [I₀, I₁, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, iso]
  change (B ⊗ₖ B)ᴴ * U * (B ⊗ₖ B) = restrictProbePassage B H
  calc
    _ = (B ⊗ₖ B)ᴴ * (U * (B ⊗ₖ I₀)) * (I₁ ⊗ₖ B) := by
      rw [lift]
      simp only [Matrix.mul_assoc]
    _ = (Bᴴ ⊗ₖ I₁) * H * (I₁ ⊗ₖ B) := by
      rw [slide, ← Matrix.mul_assoc _ (I₀ ⊗ₖ B), cap]
    _ = _ := by rw [restrictProbePassage_eq_compression, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]

end SymPlGH.CopyPartition
