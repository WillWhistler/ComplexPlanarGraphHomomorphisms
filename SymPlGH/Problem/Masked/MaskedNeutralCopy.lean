module

public import SymPlGH.Problem.Masked.MaskedNeutralCable
public import SymPlGH.Core.FiveRailExchangeLaws

/-!
# COPY of the original diagonal carrier

At a fixed output colour the neutral cable coefficients
are the transposed compressions of the range projections.
Their orthogonal sum is the identity of the class space.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I} (C : MaskedHadamardClassNumbering H S)

private abbrev D := Fin (Fintype.card I / S.card)

omit [DecidableEq I] in
private theorem rangeGram_rightSupport (support : BalancedClassSupport H S) (a b : I) :
    let L := balancedPartialMap H S a b
    (L * Lᴴ) * balancedClassMean H S = L * Lᴴ := by
  let L := balancedPartialMap H S a b
  let P := balancedClassMean H S
  have idem : P * P = P := support.projection.isIdempotentElem
  have left : P * L = L := by
    calc
      _ = P * (P * L * P) := congrArg (P * ·) (support.supported a b).symm
      _ = (P * P) * L * P := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [idem,support.supported]
  have self : Pᴴ = P := support.projection.isSelfAdjoint
  have right : Lᴴ * P = Lᴴ := by
    have read := congrArg Matrix.conjTranspose left
    simpa only [Matrix.conjTranspose_mul,self] using read
  change (L * Lᴴ) * P = L * Lᴴ
  rw [Matrix.mul_assoc,right]

private theorem compressed_range_gram (support : BalancedClassSupport H S) (a b : I) :
    C.compressedBalancedMap a b * (C.compressedBalancedMap a b)ᴴ =
      C.classInclusionᴴ * (balancedPartialMap H S a b * (balancedPartialMap H S a b)ᴴ) *
        C.classInclusion := by
  let L := balancedPartialMap H S a b
  let P := balancedClassMean H S
  let J := C.classInclusion
  have stays : L * P = L := by
    calc
      _ = (P * L * P) * P := congrArg (· * P) (support.supported a b).symm
      _ = P * L * P := by
        rw [Matrix.mul_assoc (P * L),show P * P = P from support.projection.isIdempotentElem]
      _ = _ := support.supported a b
  change (Jᴴ * L * J) * (Jᴴ * L * J)ᴴ = Jᴴ * (L * Lᴴ) * J
  calc
    _ = Jᴴ * (L * (J * Jᴴ) * Lᴴ) * J := by
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = _ := by rw [C.classInclusion_range,show balancedClassMean H S = P from rfl,stays]

private theorem neutralPassage_hostBlock (a b : I) :
    passageBlock (secondProbeExchange C.neutralPassage) a b =
      (C.compressedBalancedMap a b * (C.compressedBalancedMap a b)ᴴ)ᵀ := rfl

private theorem neutralPassage_hostBlock_product (support : BalancedClassSupport H S)
    (a b c : I) :
    passageBlock (secondProbeExchange C.neutralPassage) a b *
      passageBlock (secondProbeExchange C.neutralPassage) a c =
        if b = c then passageBlock (secondProbeExchange C.neutralPassage) a b else 0 := by
  let J := C.classInclusion
  let E (x : I) := balancedPartialMap H S a x * (balancedPartialMap H S a x)ᴴ
  have collapse :
      (Jᴴ * E c * J) * (Jᴴ * E b * J) = Jᴴ * (E c * E b) * J := by
    calc
      _ = Jᴴ * (E c * (J * Jᴴ) * E b) * J := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [C.classInclusion_range,rangeGram_rightSupport support a c]
  simp only [C.neutralPassage_hostBlock,C.compressed_range_gram support,← Matrix.transpose_mul]
  change ((Jᴴ * E c * J) * (Jᴴ * E b * J))ᵀ = if b = c then (Jᴴ * E b * J)ᵀ else 0
  rw [collapse]
  by_cases same : b = c
  · subst c
    rw [ite_eq_left (Eq.refl b),
      show E b * E b = E b from (support.rangeProjection a b).isIdempotentElem]
  · rw [ite_eq_right same,show E c * E b = 0 from support.rangeOrthogonal a (Ne.symm same),
      Matrix.mul_zero,Matrix.zero_mul,Matrix.transpose_zero]

/-- The neutral cable passes the product and coproduct of the
original coordinate COPY on its diagonal carrier. -/
theorem neutralPassage_hostCopyNatural
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (support : BalancedClassSupport H S) :
    let P := secondProbeExchange C.neutralPassage
    MatrixPassNatural (successiveCablePassage P P) P (coordinateCopy (C := I))ᴴ ∧
      MatrixPassNatural P (successiveCablePassage P P) (coordinateCopy (C := I)) := by
  let P := secondProbeExchange C.neutralPassage
  have product := (matrixPassNatural_copyProduct_iff P).mpr (C.neutralPassage_hostBlock_product support)
  have original := C.neutralPassage_unitary F hadamard support
  have unitary : Pᴴ * P = 1 ∧ P * Pᴴ = 1 :=
    reindexPassage_unitary (Equiv.prodComm _ _) (Equiv.prodComm _ _) _ original.1 original.2
  have cable := successiveCablePassage_unitary P P unitary.1 unitary.2 unitary.1 unitary.2
  exact ⟨product,by simpa only [Matrix.conjTranspose_conjTranspose] using
    (product.adjoint cable.2 unitary.1)⟩

/-- The original isolated unit passes through the neutral
cable, including the class normalization. -/
theorem neutralPassage_hostUnitNatural (support : BalancedClassSupport H S) :
    MatrixPassNatural unitCarrierPassage (secondProbeExchange C.neutralPassage)
      (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) := by
  rw [matrixPassNatural_unitPoint_iff]
  intro a
  simp only [Matrix.of_apply,one_smul,C.neutralPassage_hostBlock,C.compressed_range_gram support]
  rw [show (∑ b, (C.classInclusionᴴ *
        (balancedPartialMap H S a b * (balancedPartialMap H S a b)ᴴ) * C.classInclusion)ᵀ) =
      (C.classInclusionᴴ *
        (∑ b, balancedPartialMap H S a b * (balancedPartialMap H S a b)ᴴ) * C.classInclusion)ᵀ by
      rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.transpose_sum]]
  rw [support.rangeSum,← C.classInclusion_range]
  simp only [← Matrix.mul_assoc,C.classInclusion_isometry,Matrix.one_mul,Matrix.transpose_one]

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering
