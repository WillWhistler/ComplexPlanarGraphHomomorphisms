module

public import SymPlGH.Problem.Masked.MaskedNeutralCable

/-!
# COPY of the class code through the neutral cable

Multiplication of two mixed coefficients at a fixed output
class resolves the two middle projection indices. The
diagonal inclusion transfers this identity to the neutral
cable without changing the original carrier.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open Matrix SymPlGH.CopyPartition
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I} (C : MaskedHadamardClassNumbering H S)

abbrev MaskedNeutralCode.D := Fin (Fintype.card I / S.card)
open MaskedNeutralCode

local notation "P" => C.chargedPassage
local notation "V" => mixedProbePassage P P

private theorem mixedCoefficient_comp
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (j i s : D (I := I) (S := S)) (X : Matrix I I ℂ) :
    mixedProbeBlock P P i j (mixedProbeBlock P P s j X) =
      if i = s then mixedProbeBlock P P i j X else 0 := by
  let Q := passageBlock P
  have term (k l : D (I := I) (S := S)) :
      Q k i * (Q l s * X * Q l j) * Q k j =
        if l = k then (if i = s then Q k i * X * Q k j else 0) else 0 := by
    calc
      _ = (Q k i * Q l s) * X * (Q l j * Q k j) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [C.chargedPassage_outputProduct F hadamard j l k]
        by_cases same : l = k
        · subst l
          rw [ite_eq_left (Eq.refl k),ite_eq_left (Eq.refl k),
            C.chargedPassage_inputProduct F hadamard k i s]
          split <;> first | rfl | simp
        · rw [ite_eq_right same,ite_eq_right same,Matrix.mul_zero]
  simp only [mixedProbeBlock_apply,Matrix.mul_sum,Matrix.sum_mul]
  change (∑ k, ∑ l, Q k i * (Q l s * X * Q l j) * Q k j) =
    if i = s then ∑ k, Q k i * X * Q k j else 0
  simp only [term,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases same : i = s <;> simp [same,Q]

private theorem mixedBlock_mulVec (j i : D (I := I) (S := S)) (X : Matrix I I ℂ) :
    passageBlock V j i *ᵥ entries X = entries (mixedProbeBlock P P i j X) := by
  funext ⟨a,b⟩
  have read := mixedProbePassage_mulVec_single P P i j X a b
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_eq_single i] at read
  · simpa only [ite_true,Matrix.mulVec,dotProduct,passageBlock] using read
  · intro k _ off
    simp [off]
  · simp

private theorem mixedCable_codeProduct
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (j i s : D (I := I) (S := S)) :
    passageBlock V j i * passageBlock V j s = if i = s then passageBlock V j i else 0 := by
  apply Matrix.mulVec_injective
  funext v
  let X : Matrix I I ℂ := Matrix.of fun a b => v (a,b)
  change (passageBlock V j i * passageBlock V j s) *ᵥ entries X =
    (if i = s then passageBlock V j i else 0) *ᵥ entries X
  rw [← Matrix.mulVec_mulVec,C.mixedBlock_mulVec j s,C.mixedBlock_mulVec j i,
    C.mixedCoefficient_comp F hadamard]
  by_cases same : i = s
  · rw [ite_eq_left same,ite_eq_left same,C.mixedBlock_mulVec]
  · rw [ite_eq_right same,ite_eq_right same,Matrix.zero_mulVec]
    rfl

private theorem mixedCable_codeUnit
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (j : D (I := I) (S := S)) :
    ∑ i, passageBlock V j i = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply,passageBlock,mixedProbePassage_apply]
  let Q := passageBlock P
  change (∑ i, ∑ k, Q k i a c * Q k j d b) = _
  have onInput (k : D (I := I) (S := S)) : (∑ i, Q k i a c) = (1 : Matrix I I ℂ) a c := by
    rw [← Matrix.sum_apply]
    exact congrArg (fun B : Matrix I I ℂ => B a c) (C.chargedPassage_inputSum F hadamard k)
  have onOutput : (∑ k, Q k j d b) = (1 : Matrix I I ℂ) d b := by
    rw [← Matrix.sum_apply]
    exact congrArg (fun B : Matrix I I ℂ => B d b) (C.chargedPassage_outputSum F hadamard j)
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,onInput]
  rw [← Finset.mul_sum,onOutput]
  by_cases same : b = d
  · subst d
    simp [Matrix.one_apply]
  · have off : d ≠ b := Ne.symm same
    simp [Matrix.one_apply,same,off]

private theorem neutralCodeBlock_intertwine
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (support : BalancedClassSupport H S)
    (j i : D (I := I) (S := S)) :
    passageBlock V j i * coordinateCopy (C := I) =
      coordinateCopy (C := I) * passageBlock C.neutralPassage j i :=
  (matrixCarrierNaturality_iff_block _ _ _).mp (C.neutralPassage_diagonal F hadamard support) j i

private theorem neutralPassage_codeProduct
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (support : BalancedClassSupport H S)
    (j i s : D (I := I) (S := S)) :
    passageBlock C.neutralPassage j i * passageBlock C.neutralPassage j s =
      if i = s then passageBlock C.neutralPassage j i else 0 := by
  let J := coordinateCopy (C := I)
  have slide := C.neutralCodeBlock_intertwine F hadamard support
  have compare :
      J * (passageBlock C.neutralPassage j i * passageBlock C.neutralPassage j s) =
        J * (if i = s then passageBlock C.neutralPassage j i else 0) := by
    calc
      _ = (passageBlock V j i * passageBlock V j s) * J := by
        rw [← Matrix.mul_assoc,← slide,Matrix.mul_assoc,← slide,← Matrix.mul_assoc]
      _ = _ := by
        rw [C.mixedCable_codeProduct F hadamard]
        by_cases same : i = s
        · rw [ite_eq_left same,ite_eq_left same]
          exact slide j i
        · simp [same]
  have Jiso : Jᴴ * J = 1 := coordinateCopy_isometry
  simpa only [← Matrix.mul_assoc,Jiso,Matrix.one_mul] using congrArg (Jᴴ * ·) compare

/-- Both COPY maps of the class code pass the neutral diagonal
carrier, using the very same cut as the signed cable. -/
theorem neutralPassage_codeCopyNatural
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (support : BalancedClassSupport H S) :
    let T := C.neutralPassage
    MatrixPassNatural (successiveCablePassage T T) T (coordinateCopy (C := D (I := I) (S := S)))ᴴ ∧
      MatrixPassNatural T (successiveCablePassage T T) (coordinateCopy (C := D (I := I) (S := S))) := by
  let T := C.neutralPassage
  have product := (matrixPassNatural_copyProduct_iff T).mpr (C.neutralPassage_codeProduct F hadamard support)
  have unitary := C.neutralPassage_unitary F hadamard support
  have cable := successiveCablePassage_unitary T T unitary.1 unitary.2 unitary.1 unitary.2
  exact ⟨product,by simpa only [Matrix.conjTranspose_conjTranspose] using
    (product.adjoint cable.2 unitary.1)⟩

/-- The uniform class unit passes the neutral diagonal carrier. -/
theorem neutralPassage_codeUnitNatural
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (support : BalancedClassSupport H S) :
    MatrixPassNatural unitCarrierPassage C.neutralPassage
      (Matrix.of fun (_ : D (I := I) (S := S)) (_ : Unit) => (1 : ℂ)) := by
  rw [matrixPassNatural_unitPoint_iff]
  intro j
  simp only [Matrix.of_apply,one_smul]
  let J := coordinateCopy (C := I)
  have compare : J * (∑ i, passageBlock C.neutralPassage j i) = J * (1 : Matrix I I ℂ) := by
    rw [Matrix.mul_sum]
    calc
      _ = ∑ i, passageBlock V j i * J := by
        exact Finset.sum_congr rfl (fun i _ => (C.neutralCodeBlock_intertwine F hadamard support j i).symm)
      _ = _ := by rw [← Matrix.sum_mul,C.mixedCable_codeUnit F hadamard,Matrix.one_mul,Matrix.mul_one]
  have Jiso : Jᴴ * J = 1 := coordinateCopy_isometry
  simpa only [← Matrix.mul_assoc,Jiso,Matrix.one_mul] using congrArg (Jᴴ * ·) compare

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering
