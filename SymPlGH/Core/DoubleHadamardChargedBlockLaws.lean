module

public import SymPlGH.Core.DoubleHadamardNeutralPassage

/-!
# Projection laws for the double Hadamard charged blocks

For fixed input or output class the ratio columns form an
orthonormal basis. The adjoint Hadamard transform and the
column chart preserve these two resolutions of the identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix BigOperators

private structure ProjectionResolution {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Q : X → Matrix Y Y ℂ) : Prop where
  hermitian : ∀ x, (Q x)ᴴ = Q x
  product : ∀ x y, Q x * Q y = if x = y then Q x else 0
  total : ∑ x, Q x = 1

private theorem ProjectionResolution.conjugate
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Q : X → Matrix Y Y ℂ} (known : ProjectionResolution Q) (U : Matrix Y Y ℂ)
    (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) :
    ProjectionResolution (fun x => Uᴴ * Q x * U) := by
  refine ⟨fun x => ?_,fun x y => ?_,?_⟩
  · simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,known.hermitian,
      Matrix.mul_assoc]
  · calc
      _ = Uᴴ * (Q x * (U * Uᴴ) * Q y) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [coiso,Matrix.mul_one,known.product]
        split <;> simp
  · rw [← Matrix.sum_mul,← Matrix.mul_sum,known.total,Matrix.mul_one,iso]

private theorem ProjectionResolution.blockDiagonal
    {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {Q : Z → X → Matrix Y Y ℂ} (known : ∀ z, ProjectionResolution (Q z)) :
    ProjectionResolution (fun x => Matrix.blockDiagonal fun z => Q z x) := by
  refine ⟨fun x => ?_,fun x y => ?_,?_⟩
  · rw [Matrix.blockDiagonal_conjTranspose]
    simp only [(known _).hermitian]
  · rw [← Matrix.blockDiagonal_mul]
    by_cases same : x = y
    · subst y
      simp only [(known _).product,ite_true]
    · simp only [(known _).product,ite_eq_right same]
      exact Matrix.blockDiagonal_zero
  · ext ⟨i,z⟩ ⟨j,w⟩
    by_cases same : z = w
    · subst w
      have read := congrArg (fun B : Matrix Y Y ℂ => B i j) (known z).total
      simpa [Matrix.sum_apply,Matrix.blockDiagonal_apply,Matrix.one_apply] using read
    · simp [Matrix.sum_apply,Matrix.blockDiagonal_apply,same]

/-- The size-normalized Hadamard matrix has both unitary Gram laws. -/
theorem normalizedHadamard_unitary {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (K : Matrix D D ℂ) (hadamard : K.IsHadamard) :
    let U := hadamardClassScale D • K
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  let U := hadamardClassScale D • K
  have live : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have left : Uᴴ * U = 1 := by
    simp only [U,Matrix.conjTranspose_smul,hadamardClassScale_adjoint,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,hadamard.conjTranspose_mul]
    rw [← mul_assoc,hadamardClassScale_mul_self,inv_mul_cancel₀ live,one_smul]
  exact ⟨left,mul_eq_one_comm.mp left⟩

private theorem normalizedAdjoint_ratio {D : Type*} [Fintype D]
    (K : Matrix D D ℂ) (i j : D) :
    (hadamardClassScale D • K)ᴴ * (hadamardClassScale D • hadamardCodeRatio K i j) =
      hadamardCodeOverlap K i j := by
  simp only [Matrix.conjTranspose_smul,hadamardClassScale_adjoint,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,hadamardClassScale_mul_self,hadamardCodeOverlap]

private theorem ratio_reader {D : Type*} [Fintype D] (K : Matrix D D ℂ) (i j : D) :
    hadamardClassReaderColumn K i j = hadamardClassScale D • hadamardCodeRatio K i j := rfl

private theorem reversed_ratio_reader {D : Type*} [Fintype D] (K : Matrix D D ℂ) (i j : D) :
    hadamardClassReaderColumn (K.map star) j i = hadamardClassScale D • hadamardCodeRatio K i j := by
  ext x t
  simp only [hadamardClassReaderColumn,hadamardClassReaderBasis,hadamardCodeRatio,Matrix.of_apply,
    Matrix.map_apply,star_star,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem overlapProj_fixedFirst {D : Type*} [Fintype D] [DecidableEq D]
    (K : Matrix D D ℂ) (hadamard : K.IsHadamard) (i : D) :
    ProjectionResolution (fun j => hadamardCodeOverlap K i j * (hadamardCodeOverlap K i j)ᴴ) := by
  let _ : Nonempty D := ⟨i⟩
  let U := hadamardClassScale D • K
  let V j := hadamardClassReaderColumn K i j
  have props := hadamardClassReaderColumn_projectionLaws K i hadamard
  have R : ProjectionResolution (fun j => V j * (V j)ᴴ) := ⟨fun j => (props.1 j).1,props.2.1,props.2.2⟩
  have transported := R.conjugate U (normalizedHadamard_unitary K hadamard).1
    (normalizedHadamard_unitary K hadamard).2
  have read (j : D) : Uᴴ * V j = hadamardCodeOverlap K i j := by
    dsimp only [V]
    rw [ratio_reader,normalizedAdjoint_ratio]
  convert transported using 1
  funext j
  rw [← read j,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

private theorem overlapProj_fixedSecond {D : Type*} [Fintype D] [DecidableEq D]
    (K : Matrix D D ℂ) (hadamard : K.IsHadamard) (j : D) :
    ProjectionResolution (fun i => hadamardCodeOverlap K i j * (hadamardCodeOverlap K i j)ᴴ) := by
  let _ : Nonempty D := ⟨j⟩
  let U := hadamardClassScale D • K
  let V i := hadamardClassReaderColumn (K.map star) j i
  have props := hadamardClassReaderColumn_projectionLaws (K.map star) j (hadamard_conjEntries hadamard)
  have R : ProjectionResolution (fun i => V i * (V i)ᴴ) := ⟨fun i => (props.1 i).1,props.2.1,props.2.2⟩
  have transported := R.conjugate U (normalizedHadamard_unitary K hadamard).1
    (normalizedHadamard_unitary K hadamard).2
  have read (i : D) : Uᴴ * V i = hadamardCodeOverlap K i j := by
    dsimp only [V]
    rw [reversed_ratio_reader,normalizedAdjoint_ratio]
  convert transported using 1
  funext i
  rw [← read i,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

variable {D L : Type*} [Fintype D] [Fintype L] [DecidableEq D] [DecidableEq L]

private theorem columnChart_unitary [Nonempty L]
    (A : D → Matrix L L ℂ) (hadamard : ∀ j, (A j).IsHadamard) :
    let F := doubleHadamardColumnChart A
    Fᴴ * F = 1 ∧ F * Fᴴ = 1 := by
  let e := Equiv.prodComm D L
  let U (d : D) := hadamardClassScale L • A d
  let B := Matrix.blockDiagonal U
  have read : doubleHadamardColumnChart A = B.submatrix e e := by
    ext ⟨i,x⟩ ⟨j,y⟩
    simp [doubleHadamardColumnChart,B,U,e,Matrix.blockDiagonal_apply]
  have left : Bᴴ * B = 1 := by
    change (Matrix.blockDiagonal U)ᴴ * Matrix.blockDiagonal U = _
    rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    exact (congrArg Matrix.blockDiagonal (funext fun d =>
      (normalizedHadamard_unitary (A d) (hadamard d)).1)).trans Matrix.blockDiagonal_one
  have isometric : (doubleHadamardColumnChart A)ᴴ * doubleHadamardColumnChart A = 1 := by
    rw [read,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,left,Matrix.submatrix_one_equiv]
  exact ⟨isometric,mul_eq_one_comm.mp isometric⟩

/-- Both families of projections sum to the identity of the original
charged carrier. -/
structure DoubleHadamardChargedBlockLaws (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ) : Prop where
  hermitian : ∀ i j, (doubleHadamardChargedBlock K A i j)ᴴ = doubleHadamardChargedBlock K A i j
  rowProduct : ∀ i j k, doubleHadamardChargedBlock K A i j * doubleHadamardChargedBlock K A i k =
    if j = k then doubleHadamardChargedBlock K A i j else 0
  columnProduct : ∀ i j k, doubleHadamardChargedBlock K A i j * doubleHadamardChargedBlock K A k j =
    if i = k then doubleHadamardChargedBlock K A i j else 0
  rowSum : ∀ i, ∑ j, doubleHadamardChargedBlock K A i j = 1
  columnSum : ∀ j, ∑ i, doubleHadamardChargedBlock K A i j = 1

/-- The factored charged blocks form a magic unitary. -/
theorem doubleHadamardChargedBlock_laws [Nonempty L]
    (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ)
    (hadamardK : ∀ l, (K l).IsHadamard) (hadamardA : ∀ j, (A j).IsHadamard) :
    DoubleHadamardChargedBlockLaws K A := by
  let F := doubleHadamardColumnChart A
  have hF := columnChart_unitary A hadamardA
  have row (i : D) : ProjectionResolution (doubleHadamardChargedBlock K A i) :=
    ProjectionResolution.conjugate
      (ProjectionResolution.blockDiagonal (fun l => overlapProj_fixedFirst (K l) (hadamardK l) i)) F hF.1 hF.2
  have col (j : D) : ProjectionResolution (fun i => doubleHadamardChargedBlock K A i j) :=
    ProjectionResolution.conjugate
      (ProjectionResolution.blockDiagonal (fun l => overlapProj_fixedSecond (K l) (hadamardK l) j)) F hF.1 hF.2
  exact ⟨fun i => (row i).hermitian,fun i => (row i).product,fun i j k => (col j).product i k,
    fun i => (row i).total,fun j => (col j).total⟩

end SymPlGH.CopyPartition
