module

public import SymPlGH.Core.Checkerboard.CheckerboardMixedPassageBlocks
public import SymPlGH.Core.DoubleHadamardNeutralPassage
public import SymPlGH.Core.GradedCarrySourceCube
public import SymPlGH.Core.ProbeCompressionFaithful

/-!
# Changing the carrier coordinates of a square packet

The two independently compressed passages use the same rectangular
unitary. Each source cube and each COPY array can be read on either
occupied cut. The scalar of the unnormalized bundle is tracked before
cancelling the ambient coordinate lengths.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {D X Y Z : Type} [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype Z] in
/-- Consecutive carrier changes use the literal ordered product. -/
theorem transportCodePassage_comp (A : Matrix Y X ℂ) (B : Matrix Z Y ℂ)
    (P : Matrix (X × D) (D × X) ℂ) :
    transportCodePassage (B * A) P = transportCodePassage B (transportCodePassage A P) := by
  unfold transportCodePassage
  rw [Matrix.conjTranspose_mul]
  let I : Matrix D D ℂ := 1
  have left : (B * A) ⊗ₖ I = (B ⊗ₖ I) * (A ⊗ₖ I) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have right : I ⊗ₖ (Aᴴ * Bᴴ) = (I ⊗ₖ Aᴴ) * (I ⊗ₖ Bᴴ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  change ((B * A) ⊗ₖ I) * P * (I ⊗ₖ (Aᴴ * Bᴴ)) = _
  rw [left, right]
  simp only [I, Matrix.mul_assoc]

/-- The identity chart leaves the original passage fixed. -/
theorem transportCodePassage_one [DecidableEq X] (P : Matrix (X × D) (D × X) ℂ) :
    transportCodePassage (1 : Matrix X X ℂ) P = P := by
  rw [transportCodePassage, Matrix.conjTranspose_one, Matrix.one_kronecker_one,
    Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

omit [Fintype Y] in
/-- A scalar on the carrier comparison has its conjugate on the
other boundary of the transported passage. -/
theorem transportCodePassage_smul_carrier (s : ℂ) (U : Matrix Y X ℂ)
    (P : Matrix (X × D) (D × X) ℂ) :
    transportCodePassage (s • U) P = (s * star s) • transportCodePassage U P := by
  unfold transportCodePassage
  rw [Matrix.conjTranspose_smul, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq Y] in
/-- The rectangular comparison intertwines both forward and reverse
reads as soon as its original source coordinates are isometric. -/
theorem transportCodePassage_unitary_natural (B : Matrix Y X ℂ)
    (iso : Bᴴ * B = 1) (P : Matrix (X × D) (D × X) ℂ) :
    let Q := transportCodePassage B P
    Q * ((1 : Matrix D D ℂ) ⊗ₖ B) = (B ⊗ₖ (1 : Matrix D D ℂ)) * P ∧
    P * ((1 : Matrix D D ℂ) ⊗ₖ Bᴴ) = (Bᴴ ⊗ₖ (1 : Matrix D D ℂ)) * Q := by
  intro Q
  constructor
  · apply (matrixCarrierNaturality_iff_block P Q B).2
    intro j i
    rw [transportCodePassage_block, Matrix.mul_assoc (B * _), iso, Matrix.mul_one]
  · apply (matrixCarrierNaturality_iff_block Q P Bᴴ).2
    intro j i
    rw [transportCodePassage_block, ← Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc Bᴴ, iso, Matrix.one_mul]

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem restrict_adjoint_eq_transport (B : Matrix Y X ℂ) (P : Matrix (X × D) (D × X) ℂ) :
    restrictProbePassage Bᴴ P = transportCodePassage B P := by
  rw [restrictProbePassage_eq_compression, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, transportCodePassage, Matrix.mul_assoc]

/-- The COPY blocks survive the change of occupied coordinates. -/
theorem CheckerboardBlockProjections.transport_unitary {P : Matrix (X × D) (D × X) ℂ}
    (blocks : CheckerboardBlockProjections P) (B : Matrix Y X ℂ) (iso : Bᴴ * B = 1) (coiso : B * Bᴴ = 1) :
    CheckerboardBlockProjections (transportCodePassage B P) := by
  rw [← restrict_adjoint_eq_transport]
  apply blocks.restrictProbe Bᴴ
  · rwa [Matrix.conjTranspose_conjTranspose]
  · intro a b v
    let w := passageBlock P a b *ᵥ (Bᴴ *ᵥ v)
    refine ⟨B *ᵥ w,?_⟩
    change w = Bᴴ *ᵥ (B *ᵥ w)
    rw [Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]

/-- Both compared passages retain the same ordered source cube. -/
theorem checkerboardSourceCube_transportUnitary
    (B : Matrix Y X ℂ) (iso : Bᴴ * B = 1) (coiso : B * Bᴴ = 1)
    (S T : Matrix (D × D) (D × D) ℂ) (L R : Matrix (X × D) (D × X) ℂ)
    (cube : successiveCablePassage L R * (S ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage R L) :
    let left := transportCodePassage B L
    let right := transportCodePassage B R
    successiveCablePassage left right * (S ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ T) * successiveCablePassage right left := by
  dsimp only
  have result := checkerboardSourceCube_restrictCarrier S T L R Bᴴ
    (by rwa [Matrix.conjTranspose_conjTranspose])
    (by rw [Matrix.conjTranspose_conjTranspose, iso, Matrix.one_kronecker_one,
      Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul])
    (by rw [Matrix.conjTranspose_conjTranspose, iso, Matrix.one_kronecker_one,
      Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]) cube
  simpa only [restrict_adjoint_eq_transport] using result

end SymPlGH.CopyPartition
