module

public import SymPlGH.Core.SupportedFrobeniusProduct

/-!
# The paired regular support of a Frobenius product

The two output copies together retain the regular projection.
This suffices to restrict the algebra even when an individual
projection slide is read separately from the ambient product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

local notation "I" => (1 : Matrix X X ℂ)
theorem firstPair_mul_output (P : Matrix X X ℂ) (m : Matrix X (X × X) ℂ) :
    multiplyFirstPair (P * m) = (P ⊗ₖ I) * multiplyFirstPair m := by
  unfold multiplyFirstPair
  have pair := Matrix.submatrix_mul_equiv (P ⊗ₖ I) (m ⊗ₖ I) id (Equiv.refl _) (Equiv.prodAssoc X X X).symm
  simpa only [Equiv.coe_refl,Matrix.submatrix_id_id,← Matrix.mul_kronecker_mul,Matrix.mul_one] using pair.symm

theorem projection_at_unit (P : Matrix X X ℂ) (η : Matrix X Unit ℂ) :
    insertLeftUnit (P*η) = (P ⊗ₖ I) * insertLeftUnit η ∧
    insertRightUnit (P*η) = (I ⊗ₖ P) * insertRightUnit η := by
  unfold insertLeftUnit insertRightUnit
  have left := Matrix.submatrix_mul_equiv (P ⊗ₖ I) (η ⊗ₖ I) id (Equiv.refl _) (fun i => ((),i))
  have right := Matrix.submatrix_mul_equiv (I ⊗ₖ P) (I ⊗ₖ η) id (Equiv.refl _) (fun i => (i,()))
  constructor
  · simpa only [Equiv.coe_refl,Matrix.submatrix_id_id,← Matrix.mul_kronecker_mul,Matrix.mul_one] using left.symm
  · simpa only [Equiv.coe_refl,Matrix.submatrix_id_id,← Matrix.mul_kronecker_mul,Matrix.one_mul] using right.symm

theorem firstPair_lastInput (P : Matrix X X ℂ) (m : Matrix X (X × X) ℂ) :
    (I ⊗ₖ P) * multiplyFirstPair m = multiplyFirstPair m * (I ⊗ₖ (I ⊗ₖ P)) := by
  let t := (Equiv.prodAssoc X X X).symm
  have regroup : I ⊗ₖ (I ⊗ₖ P) = ((I ⊗ₖ I) ⊗ₖ P).submatrix t t := (Matrix.kronecker_assoc' I I P).symm
  unfold multiplyFirstPair
  rw [regroup,Matrix.one_kronecker_one,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]
  have comp := Matrix.submatrix_mul_equiv (I ⊗ₖ P) (m ⊗ₖ I) id (Equiv.refl (X × X)) t
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one] using comp


/-- A Hermitian projection carried by both copies as a product
retains the unit, associativity and adjoint Frobenius equations. -/
theorem specialDaggerFrobeniusMatrix_project_tensor
    (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ) (P : Matrix X X ℂ)
    (base : SpecialDaggerFrobeniusMatrix m η I)
    (adj : Pᴴ = P) (idem : P * P = P)
    (tensorSupport : m * (P ⊗ₖ P) = P * m) :
    SpecialDaggerFrobeniusMatrix (P * m * (P ⊗ₖ P)) (P * η) P := by
  let M := P * m * (P ⊗ₖ P)
  have mOut : M = P*m := by
    dsimp only [M]
    rw [Matrix.mul_assoc,tensorSupport,← Matrix.mul_assoc,idem]
  have mIn : M = m*(P ⊗ₖ P) := mOut.trans tensorSupport.symm
  have keepL : M * (P ⊗ₖ I) = M := by
    rw [mIn, Matrix.mul_assoc,← Matrix.mul_kronecker_mul,idem,Matrix.mul_one]
  have keepR : M * (I ⊗ₖ P) = M := by
    rw [mIn, Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_one,idem]
  have mAdj : Mᴴ = mᴴ * P := by rw [mOut,Matrix.conjTranspose_mul,adj]
  have dSupport : (P ⊗ₖ P) * mᴴ = mᴴ * P := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,adj] using
      congrArg Matrix.conjTranspose tensorSupport
  have dRight : (I ⊗ₖ P) * Mᴴ = Mᴴ := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,adj] using
      congrArg Matrix.conjTranspose keepR
  have shifted : multiplyFirstPair M = (P ⊗ₖ I) * multiplyFirstPair m := by
    rw [mOut,firstPair_mul_output]
  have inner : I ⊗ₖ M = (I ⊗ₖ P) * (I ⊗ₖ m) := by rw [mOut,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have outer : (I ⊗ₖ M)ᴴ = (I ⊗ₖ mᴴ) * (I ⊗ₖ P) := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,adj]
      using congrArg Matrix.conjTranspose inner
  change SpecialDaggerFrobeniusMatrix M (P * η) P
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [(projection_at_unit P η).1,← Matrix.mul_assoc,keepL,mOut,Matrix.mul_assoc,base.leftUnit,Matrix.mul_one]
  · rw [(projection_at_unit P η).2,← Matrix.mul_assoc,keepR,mOut,Matrix.mul_assoc,base.rightUnit,Matrix.mul_one]
  · rw [shifted,inner,← Matrix.mul_assoc M,keepL,← Matrix.mul_assoc M,keepR,mOut,
      Matrix.mul_assoc P,Matrix.mul_assoc P,base.assoc]
  · calc
      M * Mᴴ = P * (m * mᴴ) * P := by
        rw [mAdj,mOut]
        simp only [Matrix.mul_assoc]
      _ = P := by rw [base.special,Matrix.mul_one,idem]
  · let T := multiplyFirstPair M * (I ⊗ₖ M)ᴴ
    have keepLast : (I ⊗ₖ P) * T = T := by
      change (I ⊗ₖ P) * (multiplyFirstPair M * (I ⊗ₖ M)ᴴ) =
        multiplyFirstPair M * (I ⊗ₖ M)ᴴ
      simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
      rw [← Matrix.mul_assoc,firstPair_lastInput,Matrix.mul_assoc,← Matrix.mul_kronecker_mul,
        Matrix.one_mul,dRight]
    have keepFirst : (P ⊗ₖ I) * T = T := by
      dsimp only [T]
      rw [shifted,← Matrix.mul_assoc (P ⊗ₖ I),← Matrix.mul_assoc (P ⊗ₖ I),
        ← Matrix.mul_kronecker_mul,idem,Matrix.one_mul]
    have keep : (P ⊗ₖ P) * T = T := by
      calc
        _ = (P ⊗ₖ I) * ((I ⊗ₖ P) * T) := by
          rw [← Matrix.mul_assoc (P ⊗ₖ I) (I ⊗ₖ P) T,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
        _ = _ := by rw [keepLast,keepFirst]
    have raw : multiplyFirstPair m * (I ⊗ₖ mᴴ) = mᴴ * m := by
      simpa only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using base.frobenius.symm
    have unfurl : T = (P ⊗ₖ I) * (mᴴ * m) * (I ⊗ₖ P) := by
      calc
        T = (P ⊗ₖ I) * (multiplyFirstPair m * (I ⊗ₖ mᴴ)) * (I ⊗ₖ P) := by
          dsimp only [T]
          rw [shifted,outer]
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [raw]
    have absorbing : (P ⊗ₖ P) * (P ⊗ₖ I) = P ⊗ₖ P := by
      rw [← Matrix.mul_kronecker_mul,idem,Matrix.mul_one]
    have joined : (P ⊗ₖ P) * T = mᴴ * M := by
      calc
        _ = (((P ⊗ₖ P) * (P ⊗ₖ I)) * mᴴ) * m * (I ⊗ₖ P) := by
          rw [unfurl]
          simp only [Matrix.mul_assoc]
        _ = (mᴴ * M) * (I ⊗ₖ P) := by
          rw [absorbing,dSupport,Matrix.mul_assoc mᴴ P m,← mOut]
        _ = _ := by rw [Matrix.mul_assoc,keepR]
    have pM : P*M=M := by rw [mOut,← Matrix.mul_assoc,idem]
    change Mᴴ * M = T
    rw [mAdj,Matrix.mul_assoc,pM,← joined,keep]

end SymPlGH.CopyPartition
