module

public import SymPlGH.Problem.Masked.MaskedClassInclusion
public import SymPlGH.Core.DoubleHadamardChargedBlockLaws
public import SymPlGH.Core.ProbeCopyBlocks
public import SymPlGH.Core.JointTransparentCablePoint
public import SymPlGH.Core.SuccessivePassageUnitarity

/-!
# The charged passage through the original carrier

The normalized class range carries the code input. The ordinary
projection resolutions give unitarity and the natural COPY maps
in this same class basis.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I} (C : MaskedHadamardClassNumbering H S)

abbrev MaskedChargedPassageLaws.D := Fin (Fintype.card I / S.card)
open MaskedChargedPassageLaws

/-- The balanced partial map between class indicators. -/
def compressedBalancedMap (a b : I) : Matrix (D (I := I) (S := S)) (D (I := I) (S := S)) ℂ :=
  C.classInclusionᴴ * balancedPartialMap H S a b * C.classInclusion

/-- The actual charged kernel restricted to the class-code
ports, in input order class and carrier and output order
carrier and class. -/
def chargedPassage : Matrix (I × D (I := I) (S := S)) (D (I := I) (S := S) × I) ℂ :=
  Matrix.of fun a b => C.compressedBalancedMap a.1 b.2 b.1 a.2

/-- The block `(j, i)` of the charged passage is the doubly Hadamard charged block of the row and
    column factors at `(i, j)`, restricted to the class columns. -/
theorem chargedPassage_block
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (i j : D (I := I) (S := S)) :
    passageBlock C.chargedPassage j i =
      (doubleHadamardChargedBlock F.rowFactor F.columnFactor i j).submatrix C.column C.column := by
  ext a b
  change (C.classInclusionᴴ * balancedPartialMap H S a b * C.classInclusion) i j = _
  rw [C.compress_balancedPartialMap F hadamard]
  rfl

/-- Every block of the charged passage is Hermitian. -/
theorem chargedPassage_block_hermitian
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (i j : D (I := I) (S := S)) :
    (passageBlock C.chargedPassage j i)ᴴ = passageBlock C.chargedPassage j i := by
  let _ : Nonempty S := ⟨C.anchor⟩
  have laws := doubleHadamardChargedBlock_laws F.rowFactor F.columnFactor F.rowHadamard F.columnHadamard
  rw [C.chargedPassage_block F hadamard,Matrix.conjTranspose_submatrix,laws.hermitian]

/-- For a masked double Hadamard form, the charged passage blocks with a common output index are
    orthogonal idempotents in the input index. -/
theorem chargedPassage_inputProduct
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (j i k : D (I := I) (S := S)) :
    passageBlock C.chargedPassage j i * passageBlock C.chargedPassage j k =
      if i = k then passageBlock C.chargedPassage j i else 0 := by
  let _ : Nonempty S := ⟨C.anchor⟩
  have laws := doubleHadamardChargedBlock_laws F.rowFactor F.columnFactor F.rowHadamard F.columnHadamard
  rw [C.chargedPassage_block F hadamard i j,C.chargedPassage_block F hadamard k j,
    Matrix.submatrix_mul_equiv,laws.columnProduct]
  by_cases same : i = k <;> simp [same,Matrix.submatrix_zero]

/-- For a masked double Hadamard form, the charged passage blocks with a common input index are
    orthogonal idempotents in the output index. -/
theorem chargedPassage_outputProduct
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (i j k : D (I := I) (S := S)) :
    passageBlock C.chargedPassage j i * passageBlock C.chargedPassage k i =
      if j = k then passageBlock C.chargedPassage j i else 0 := by
  let _ : Nonempty S := ⟨C.anchor⟩
  have laws := doubleHadamardChargedBlock_laws F.rowFactor F.columnFactor F.rowHadamard F.columnHadamard
  rw [C.chargedPassage_block F hadamard i j,C.chargedPassage_block F hadamard i k,
    Matrix.submatrix_mul_equiv,laws.rowProduct]
  by_cases same : j = k <;> simp [same,Matrix.submatrix_zero]

private theorem originalCarrier_resolution
    (B : (D (I := I) (S := S)) → Matrix
      ((D (I := I) (S := S)) × S) ((D (I := I) (S := S)) × S) ℂ)
    (total : ∑ j, B j = 1) : (∑ j, (B j).submatrix C.column C.column) = 1 := by
  ext a b
  have value := congrArg (fun M : Matrix
      ((D (I := I) (S := S)) × S) ((D (I := I) (S := S)) × S) ℂ =>
      M (C.column a) (C.column b)) total
  simpa only [Matrix.sum_apply,Matrix.submatrix_apply,Matrix.one_apply,C.column.injective.eq_iff] using value

/-- The blocks of the charged passage at a fixed output sum to the identity. -/
theorem chargedPassage_inputSum (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (j : D (I := I) (S := S)) : (∑ i, passageBlock C.chargedPassage j i) = 1 := by
  let _ : Nonempty S := ⟨C.anchor⟩
  have laws := doubleHadamardChargedBlock_laws F.rowFactor F.columnFactor F.rowHadamard F.columnHadamard
  simp only [C.chargedPassage_block F hadamard]
  exact C.originalCarrier_resolution _ (laws.columnSum j)

/-- For a masked double Hadamard form, the charged passage blocks with a fixed input index sum to
    the identity over the output index. -/
theorem chargedPassage_outputSum (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (i : D (I := I) (S := S)) : (∑ j, passageBlock C.chargedPassage j i) = 1 := by
  let _ : Nonempty S := ⟨C.anchor⟩
  have laws := doubleHadamardChargedBlock_laws F.rowFactor F.columnFactor F.rowHadamard F.columnHadamard
  simp only [C.chargedPassage_block F hadamard]
  exact C.originalCarrier_resolution _ (laws.rowSum i)

/-- The class-code passage is unitary on the original charged carrier. -/
theorem chargedPassage_unitary
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) :
    C.chargedPassageᴴ * C.chargedPassage = 1 ∧ C.chargedPassage * C.chargedPassageᴴ = 1 := by
  have resolve := C.chargedPassage_outputSum F hadamard
  have iso : C.chargedPassageᴴ * C.chargedPassage = 1 := by
    ext ⟨i,x⟩ ⟨k,y⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type_right]
    change (∑ j, ((passageBlock C.chargedPassage j i)ᴴ * passageBlock C.chargedPassage j k) x y) = _
    simp only [C.chargedPassage_block_hermitian F hadamard,C.chargedPassage_inputProduct F hadamard]
    by_cases same : i = k
    · subst k
      rw [show (∑ j, (if i = i then passageBlock C.chargedPassage j i else 0) x y) =
          (∑ j, passageBlock C.chargedPassage j i) x y by simp only [ite_true,Matrix.sum_apply],
          resolve]
      simp [Matrix.one_apply]
    · simp [same]
  exact ⟨iso,(Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp iso⟩

/-- Both the COPY product and coproduct are natural for the
charged passage of this code. -/
theorem chargedPassage_copyNatural
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) :
    let P := C.chargedPassage
    MatrixPassNatural (successiveCablePassage P P) P (coordinateCopy (C := D (I := I) (S := S)))ᴴ ∧
      MatrixPassNatural P (successiveCablePassage P P) (coordinateCopy (C := D (I := I) (S := S))) := by
  let P := C.chargedPassage
  have product := (matrixPassNatural_copyProduct_iff P).mpr (C.chargedPassage_inputProduct F hadamard)
  have unitary := C.chargedPassage_unitary F hadamard
  have cableUnitary := successiveCablePassage_unitary P P unitary.1 unitary.2 unitary.1 unitary.2
  exact ⟨product,by simpa only [Matrix.conjTranspose_conjTranspose] using
    (product.adjoint cableUnitary.2 unitary.1)⟩

/-- A carrier passes the uniform code unit. -/
theorem chargedPassage_unitNatural
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) :
    MatrixPassNatural unitCarrierPassage C.chargedPassage
      (Matrix.of fun (_ : D (I := I) (S := S)) (_ : Unit) => (1 : ℂ)) := by
  rw [matrixPassNatural_unitPoint_iff]
  intro j
  simpa only [Matrix.of_apply,one_smul] using C.chargedPassage_inputSum F hadamard j

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering
