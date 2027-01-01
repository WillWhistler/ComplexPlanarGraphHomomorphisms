module

public import SymPlGH.Core.Checkerboard.CheckerboardSourceCubeProduct

/-!
# The insertion and projection of an enclosed checkerboard packet

The outer states and the outer covectors are separate maps.
The state identity on one shore and the anchor identity on
the other give their respective one-sided passage laws.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {C X Y Z : Type*} [Fintype C] [DecidableEq C]
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Y]

def CheckerboardPacketRetraction.unitEnds : Y ≃ Unit × (Y × Unit) where
  toFun y := ((),y,())
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨⟨⟩,y,⟨⟩⟩; rfl
open CheckerboardPacketRetraction

omit [Fintype Y] [DecidableEq Y] in
private theorem unitEnds_read (M : Matrix Y Y ℂ) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ (M ⊗ₖ (1 : Matrix Unit Unit ℂ))).submatrix unitEnds unitEnds = M := by
  ext i j
  simp [unitEnds]

/-- Insert the two outer states in the original order of the word. -/
def checkerboardPacketInsert (u : Matrix X Unit ℂ) (v : Matrix Z Unit ℂ) :
    Matrix (X × (Y × Z)) Y ℂ :=
  (u ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ v)).submatrix id unitEnds

/-- Evaluate the two outer covectors on the same word. -/
def checkerboardPacketProject (a : Matrix Unit X ℂ) (b : Matrix Unit Z ℂ) :
    Matrix Y (X × (Y × Z)) ℂ :=
  (a ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ b)).submatrix unitEnds id

/-- The two scalar pairings give a retraction on the middle packet. -/
theorem checkerboardPacketProject_insert
    (u : Matrix X Unit ℂ) (v : Matrix Z Unit ℂ) (a : Matrix Unit X ℂ) (b : Matrix Unit Z ℂ)
    (left : a * u = 1) (right : b * v = 1) :
    checkerboardPacketProject a b * checkerboardPacketInsert u v = (1 : Matrix Y Y ℂ) := by
  change ((a ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ b)).submatrix unitEnds (Equiv.refl (X × (Y × Z)))) *
    ((u ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ v)).submatrix (Equiv.refl (X × (Y × Z))) unitEnds) = _
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    left, right, Matrix.one_mul, unitEnds_read]

private def emptyPacketPassage : Matrix (Unit × C) (C × Unit) ℂ :=
  Matrix.of fun p q => if p.2 = q.1 then 1 else 0

omit [Fintype C] in
private theorem emptyPacketPassage_block (j i : C) :
    passageBlock emptyPacketPassage j i = if j = i then (1 : Matrix Unit Unit ℂ) else 0 := by
  ext ⟨⟩ ⟨⟩
  by_cases same : j = i <;> simp [same, emptyPacketPassage, passageBlock]

omit [Fintype Y] [DecidableEq Y] in
private theorem emptyPacketEnds_block (M : Matrix (Y × C) (C × Y) ℂ) (j i : C) :
    passageBlock (successiveCarrierPassage emptyPacketPassage (successiveCarrierPassage M emptyPacketPassage)) j i =
      (1 : Matrix Unit Unit ℂ) ⊗ₖ (passageBlock M j i ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  rw [passageBlock_successiveCarrierPassage, Finset.sum_eq_single i]
  · rw [emptyPacketPassage_block, ite_eq_left rfl, passageBlock_successiveCarrierPassage, Finset.sum_eq_single j]
    · rw [emptyPacketPassage_block, ite_eq_left rfl]
    · intro k _ off
      simp only [emptyPacketPassage_block, ite_eq_right (Ne.symm off), Matrix.kronecker_zero]
    · simp
  · intro k _ off
    simp only [emptyPacketPassage_block, ite_eq_right off, Matrix.zero_kronecker]
  · simp

omit [Fintype X] [Fintype Z] in
private theorem insert_mul (u : Matrix X Unit ℂ) (v : Matrix Z Unit ℂ) (M : Matrix Y Y ℂ) :
    checkerboardPacketInsert u v * M = (u ⊗ₖ (M ⊗ₖ v)).submatrix id unitEnds := by
  calc
    _ = (u ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ v)).submatrix id unitEnds *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ (M ⊗ₖ (1 : Matrix Unit Unit ℂ))).submatrix unitEnds unitEnds := by
      rw [unitEnds_read, checkerboardPacketInsert]
      rfl
    _ = _ := by
      rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- Passing the host strand through the two transparent states
gives the original middle passage. -/
theorem checkerboardPacketInsert_natural
    (A : Matrix (X × C) (C × X) ℂ) (M : Matrix (Y × C) (C × Y) ℂ) (B : Matrix (Z × C) (C × Z) ℂ)
    (u : Matrix X Unit ℂ) (v : Matrix Z Unit ℂ)
    (left : ∀ j i, passageBlock A j i * u = if j = i then u else 0)
    (right : ∀ j i, passageBlock B j i * v = if j = i then v else 0) :
    successiveCarrierPassage A (successiveCarrierPassage M B) *
        ((1 : Matrix C C ℂ) ⊗ₖ checkerboardPacketInsert u v) =
      (checkerboardPacketInsert u v ⊗ₖ (1 : Matrix C C ℂ)) * M := by
  let I : Matrix Y Y ℂ := 1
  let V := emptyPacketPassage (C := C)
  have l (j i) : passageBlock A j i * u = u * passageBlock V j i := by
    rw [left, emptyPacketPassage_block]
    by_cases same : j = i <;> simp [same]
  have r (j i) : passageBlock B j i * v = v * passageBlock V j i := by
    rw [right, emptyPacketPassage_block]
    by_cases same : j = i <;> simp [same]
  have identity (j i : C) : passageBlock M j i * I = I * passageBlock M j i := by simp [I]
  have last := successiveCarrierPassage_hostChart_slide M B M V I v identity r
  apply (matrixCarrierNaturality_iff_block _ _ _).mpr
  intro j i
  have move := successiveCarrierPassage_hostChart_slide A (successiveCarrierPassage M B)
    V (successiveCarrierPassage M V) u (I ⊗ₖ v) l last j i
  change (passageBlock (successiveCarrierPassage A (successiveCarrierPassage M B)) j i).submatrix
    id (Equiv.refl (X × (Y × Z))) *
      (u ⊗ₖ (I ⊗ₖ v)).submatrix (Equiv.refl (X × (Y × Z))) unitEnds = _
  rw [Matrix.submatrix_mul_equiv, move, emptyPacketEnds_block,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]
  exact (insert_mul u v (passageBlock M j i)).symm

end SymPlGH.CopyPartition
