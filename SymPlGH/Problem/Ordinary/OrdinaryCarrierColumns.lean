module

public import SymPlGH.Problem.Ordinary.OrdinaryCarrierAction
public import SymPlGH.Core.OpenedPassageUnitColumns
public import SymPlGH.Core.Code.CodeProjectionReaderSlide
public import SymPlGH.Literature.CodeDiagramNativeVacuum

/-!
# Sliding the original carrier across the placed code columns

The code column of an operator is its action on the transparent
physical cup. The conjugated operator commutes with the original
carrier crossing, which gives the required four-site slide.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH CopyPartition
open scoped Matrix Classical Kronecker

variable {C A : Type} [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A]

local notation "Pair" => C × C
local notation "I" => (1 : Matrix C C ℂ)
local notation "I₂" => (1 : Matrix Pair Pair ℂ)
local notation "Iᵃ" => (1 : Matrix A A ℂ)
local notation "R[" R "]" => (successiveCarrierPassage (successiveCablePassage R R) (successiveCablePassage R R))

omit [Fintype C] [DecidableEq C] in
/-- Read an ordinary operator as the column of its two original
ordered matrix indices. -/
def ordinaryOperatorColumn (X : Matrix C C ℂ) : Matrix Pair Unit ℂ :=
  fun i _ => X i.1 i.2

private theorem firstSite_cup (X : Matrix C C ℂ) :
    (X ⊗ₖ I) * (codeCarrierCup : Matrix Pair Unit ℂ) = ordinaryOperatorColumn X := by
  ext ⟨a,b⟩ u
  cases u
  change (∑ p : Pair, (X a p.1 * I b p.2) * I p.1 p.2) = X a b
  simp only [Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp

private theorem pairedPassage_column_slide
    (R : Matrix Pair Pair ℂ) (X : Matrix C C ℂ) (iso : Rᴴ*R = 1) (coiso : R*Rᴴ = 1)
    (cup : MatrixPassNatural unitCarrierPassage (successiveCablePassage R R) codeCarrierCup)
    (defect : Commute (ordinaryBraidDefect R) (X ⊗ₖ I₂)) (v : Matrix Pair Unit ℂ) :
    R[R] * columnTensor (ordinaryOperatorColumn X) (R*v) =
      (R ⊗ₖ I₂) * (R[R] * columnTensor (ordinaryOperatorColumn X) v) := by
  let W := R[R]
  let Z := (X ⊗ₖ I) ⊗ₖ I₂
  let Y := ordinaryFirstThree (ordinaryBraidDelta R X)
  let omega : Matrix Pair Unit ℂ := codeCarrierCup
  let x := ordinaryOperatorColumn X
  have slide : W*Z = Y*W := ordinaryPairedPassage_conjugates_firstSite R X iso coiso
  have commutes : (R ⊗ₖ I₂)*Y = Y*(R ⊗ₖ I₂) :=
    (ordinaryPairedPassageDelta_commutes R X iso coiso defect).eq
  have cupMove (w : Matrix Pair Unit ℂ) :
      W * columnTensor omega w = columnTensor w omega :=
    matrixPassNatural_unit_column W omega (cup.successive_carrier_point cup) w
  have read (w : Matrix Pair Unit ℂ) :
      Z * columnTensor omega w = columnTensor x w := by
    change ((X ⊗ₖ I) ⊗ₖ I₂) * columnTensor omega w = _
    rw [kronecker_mul_columnTensor, Matrix.one_mul]
    exact congrArg (fun z => columnTensor z w) (firstSite_cup X)
  have transport (w : Matrix Pair Unit ℂ) :
      W * columnTensor x w = Y * columnTensor w omega := by
    rw [← read w, ← Matrix.mul_assoc, slide, Matrix.mul_assoc, cupMove]
  change W * columnTensor x (R*v) = (R ⊗ₖ I₂) * (W * columnTensor x v)
  rw [transport, transport, ← Matrix.mul_assoc, commutes, Matrix.mul_assoc,
    kronecker_mul_columnTensor, Matrix.one_mul]

/-- If each original code column is a commuting anchored operator
applied to the cup, the full paired passage slides through the
physical carrier crossing at the original numbering. -/
theorem ordinaryPairedPassage_hostSlide
    (R : Matrix Pair Pair ℂ) (J : Matrix Pair A ℂ) (X : A → Matrix C C ℂ)
    (columns : ∀ a p, J p a = X a p.1 p.2)
    (iso : Rᴴ*R = 1) (coiso : R*Rᴴ = 1)
    (cup : MatrixPassNatural unitCarrierPassage (successiveCablePassage R R) codeCarrierCup)
    (defect : ∀ a, Commute (ordinaryBraidDefect R) (X a ⊗ₖ I₂)) :
    R[R] * (J ⊗ₖ R) = (R ⊗ₖ I₂) * (R[R] * (J ⊗ₖ I₂)) := by
  let W := R[R]
  ext p ⟨a,b⟩
  let u : Matrix A Unit ℂ := Matrix.single a () 1
  let v : Matrix Pair Unit ℂ := Matrix.single b () 1
  have column : J*u = ordinaryOperatorColumn (X a) := by
    ext i z
    cases z
    simp only [u, Matrix.mul_single_apply_same, mul_one, columns, ordinaryOperatorColumn]
  let pin : Matrix (A × Pair) Unit ℂ := Matrix.single (a,b) () 1
  have asProduct : pin = columnTensor u v := (columnTensor_single a b).symm
  have equal : (W * (J ⊗ₖ R)) * pin = ((R ⊗ₖ I₂) * (W * (J ⊗ₖ I₂))) * pin := by
    rw [asProduct, Matrix.mul_assoc W, Matrix.mul_assoc (R ⊗ₖ I₂), Matrix.mul_assoc W,
      kronecker_mul_columnTensor, kronecker_mul_columnTensor, column, Matrix.one_mul]
    exact pairedPassage_column_slide R (X a) iso coiso cup (defect a) v
  have h := congrArg (fun T : Matrix (Pair × Pair) Unit ℂ => T p ()) equal
  simpa only [pin, Matrix.mul_single_apply_same, mul_one] using h

/-- The isometric half-passage slide transports the original
four-site equation to the pair of code labels. -/
theorem ordinaryRestrictedPair_hostSlide
    (R : Matrix Pair Pair ℂ) (J : Matrix Pair A ℂ)
    (C₀ : Matrix (C × A) (A × C) ℂ) (iso : Jᴴ * J = 1)
    (inclusion : MatrixPassNatural C₀ (successiveCablePassage R R) J)
    (slide : R[R] * (J ⊗ₖ R) = (R ⊗ₖ I₂) * (R[R] * (J ⊗ₖ I₂))) :
    let P := successiveCarrierPassage C₀ C₀
    P * (Iᵃ ⊗ₖ R) = (R ⊗ₖ Iᵃ) * P := by
  intro P
  let W := R[R]
  let F := I₂ ⊗ₖ J
  have fIso : Fᴴ*F = 1 := by
    simp only [F, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, iso, Matrix.one_kronecker_one]
  have through : W * (J ⊗ₖ I₂) = F * P := inclusion.successiveCarrier inclusion
  have left : J ⊗ₖ R = (J ⊗ₖ I₂) * (Iᵃ ⊗ₖ R) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have right : (R ⊗ₖ I₂) * F = F * (R ⊗ₖ Iᵃ) := by
    simp only [F, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have equal : F * (P * (Iᵃ ⊗ₖ R)) = F * ((R ⊗ₖ Iᵃ) * P) := by
    change W * (J ⊗ₖ R) = (R ⊗ₖ I₂) * (W * (J ⊗ₖ I₂)) at slide
    rw [left, ← Matrix.mul_assoc W, through, ← Matrix.mul_assoc (R ⊗ₖ I₂), right,
      Matrix.mul_assoc F, Matrix.mul_assoc F] at slide
    exact slide
  have remove := congrArg (Fᴴ * ·) equal
  simpa only [← Matrix.mul_assoc Fᴴ F, fIso, Matrix.one_mul] using remove

end SymPlGH
