module

public import SymPlGH.Core.Checkerboard.CheckerboardSourceCubeProduct
public import SymPlGH.Core.GradedRightCarryChart
public import SymPlGH.Core.SupportedCarrierWordPassage

/-!
# Restrict the source cube to the balanced carry

The ordered product of the two source cubes descends through
the balanced isometry. The quotient equation for the opposite
passage suffices to preserve its balanced cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A common invariant carrier preserves both contractions of
the prescribed source cube with their original source matrices. -/
theorem checkerboardSourceCube_restrictCarrier
    (S T : Matrix (I × I) (I × I) ℂ)
    (L R : Matrix (X × I) (I × X) ℂ) (J : Matrix X Y ℂ) (iso : Jᴴ * J = 1)
    (keepL : L * ((1 : Matrix I I ℂ) ⊗ₖ (J * Jᴴ)) =
      ((J * Jᴴ) ⊗ₖ (1 : Matrix I I ℂ)) * L)
    (keepR : R * ((1 : Matrix I I ℂ) ⊗ₖ (J * Jᴴ)) =
      ((J * Jᴴ) ⊗ₖ (1 : Matrix I I ℂ)) * R)
    (cube : successiveCablePassage L R * (S ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage R L) :
    let l := restrictProbePassage J L
    let r := restrictProbePassage J R
    successiveCablePassage l r * (S ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ T) * successiveCablePassage r l := by
  intro l r
  have slideL := restrictProbePassage_block_slide_of_projection L J iso keepL
  have slideR := restrictProbePassage_block_slide_of_projection R J iso keepR
  have product (A B : Matrix X X ℂ) (C D : Matrix Y Y ℂ)
      (left : A * J = J * C) (right : B * J = J * D) :
      Jᴴ * (A * B) * J = C * D := by
    calc
      _ = Jᴴ * (A * (B * J)) := by simp only [Matrix.mul_assoc]
      _ = Jᴴ * ((A * J) * D) := by rw [right, Matrix.mul_assoc]
      _ = (Jᴴ * J) * (C * D) := by rw [left]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso, Matrix.one_mul]
  apply (checkerboardSourceCube_iff_blocks l r S T).mpr
  intro b z y x
  have read := (checkerboardSourceCube_iff_blocks L R S T).mp cube b z y x
  have compressed := congrArg (fun A : Matrix X X ℂ => Jᴴ * A * J) read
  have lRead (p : I × I) :
      Jᴴ * (passageBlock L b p.1 * passageBlock R z p.2) * J =
        passageBlock l b p.1 * passageBlock r z p.2 :=
    product _ _ _ _ (slideL b p.1) (slideR z p.2)
  have rRead (p : I × I) :
      Jᴴ * (passageBlock R p.1 y * passageBlock L p.2 x) * J =
        passageBlock r p.1 y * passageBlock l p.2 x :=
    product _ _ _ _ (slideR p.1 y) (slideL p.2 x)
  simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, lRead, rRead] using compressed

omit [DecidableEq X] [DecidableEq Y] in
/-- An ordered quotient intertwiner between Hermitian block
passages also preserves the kernel of the quotient. -/
theorem quotientCarrier_preserves_support
    (P : Matrix (X × I) (I × X) ℂ) (Q : Matrix (Y × I) (I × Y) ℂ)
    (F : Matrix Y X ℂ)
    (source : ∀ z y, (passageBlock P z y).IsHermitian)
    (target : ∀ z y, (passageBlock Q z y).IsHermitian)
    (natural : Q * ((1 : Matrix I I ℂ) ⊗ₖ F) = (F ⊗ₖ (1 : Matrix I I ℂ)) * P) :
    P * ((1 : Matrix I I ℂ) ⊗ₖ (Fᴴ * F)) =
      ((Fᴴ * F) ⊗ₖ (1 : Matrix I I ℂ)) * P := by
  apply (matrixCarrierNaturality_iff_block P P _).mpr
  intro z y
  have h := (matrixCarrierNaturality_iff_block P Q F).mp natural z y
  have adj := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, (source z y).eq, (target z y).eq] at adj
  rw [← Matrix.mul_assoc, ← adj, Matrix.mul_assoc Fᴴ, h, ← Matrix.mul_assoc]

variable {J C : Type} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

/-- The prescribed source cube descends to the fine carry
after the two ordered passages preserve the balanced support. -/
theorem checkerboardSourceCube_balancedCarry
    (parent : J → C) (phase : J → ℂ) (unit : ∀ j, star (phase j) * phase j = 1)
    (S T : Matrix (I × I) (I × I) ℂ)
    (L R : Matrix (C × I) (I × C) ℂ) (l r : Matrix (J × I) (I × J) ℂ)
    (first : successiveCablePassage L R * (S ⊗ₖ (1 : Matrix C C ℂ)) =
      ((1 : Matrix C C ℂ) ⊗ₖ T) * successiveCablePassage R L)
    (second : successiveCablePassage l r * (T ⊗ₖ (1 : Matrix J J ℂ)) =
      ((1 : Matrix J J ℂ) ⊗ₖ T) * successiveCablePassage r l)
    (keepL :
      let F := rightCarryFusion parent phase
      let A := successiveCarrierPassage L l
      A * ((1 : Matrix I I ℂ) ⊗ₖ (Fᴴ * F)) = ((Fᴴ * F) ⊗ₖ (1 : Matrix I I ℂ)) * A)
    (keepR :
      let F := rightCarryFusion parent phase
      let A := successiveCarrierPassage R r
      A * ((1 : Matrix I I ℂ) ⊗ₖ (Fᴴ * F)) = ((Fᴴ * F) ⊗ₖ (1 : Matrix I I ℂ)) * A) :
    let A := rightCarryPassage parent phase (successiveCarrierPassage L l)
    let B := rightCarryPassage parent phase (successiveCarrierPassage R r)
    successiveCablePassage A B * (S ⊗ₖ (1 : Matrix J J ℂ)) =
      ((1 : Matrix J J ℂ) ⊗ₖ T) * successiveCablePassage B A := by
  have iso : ((rightCarryFusion parent phase)ᴴ)ᴴ * (rightCarryFusion parent phase)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, rightCarryFusion_coisometry _ _ unit]
  refine checkerboardSourceCube_restrictCarrier S T _ _ _ iso ?_ ?_
    (checkerboardSourceCube_successive S T T L R l r first second)
  · simpa only [Matrix.conjTranspose_conjTranspose] using keepL
  · simpa only [Matrix.conjTranspose_conjTranspose] using keepR

end SymPlGH.CopyPartition
