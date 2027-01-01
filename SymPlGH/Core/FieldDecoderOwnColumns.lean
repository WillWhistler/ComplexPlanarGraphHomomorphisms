module

public import SymPlGH.Core.FieldDecoderOpposite
public import SymPlGH.Core.Checkerboard.CheckerboardEncoderCopyProduct
public import SymPlGH.Core.GradedRightCarryChart

/-!
# The own passage fixes the original field decoder column

The adjoint of the original decoder is a COPY product of the
two occupied charts. Each factor keeps its actual matched
column when the passage visits them in order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker Classical

variable {C X Y : Type} [Fintype C] [DecidableEq C] [Fintype X] [Fintype Y]

private theorem ownBlock_entry (A : Matrix X X ℂ) (B : Matrix Y Y ℂ)
    (E : Matrix X C ℂ) (D : Matrix Y C ℂ) (i : C) (x : X) (y : Y) :
    ((A ⊗ₖ B) *ᵥ (checkerboardEncoderCopyProduct E D).col i) (x,y) =
      (A *ᵥ E.col i) x * (B *ᵥ D.col i) y := by
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.row,Matrix.col_apply,Matrix.kronecker_apply,
    checkerboardEncoderCopyProduct_apply,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- The actual product decoder has the own matched columns on the
two original charts, including any zero columns. -/
theorem fieldPacketDecoder_ownMatching
    (J : Matrix C X ℂ) (K : Matrix C Y ℂ) (scalar : ℂ)
    (L : Matrix (X × C) (C × X) ℂ) (R : Matrix (Y × C) (C × Y) ℂ)
    (left : ∀ a i, passageBlock L a i *ᵥ Jᴴ.col i = if a = i then Jᴴ.col i else 0)
    (right : ∀ a i, passageBlock R a i *ᵥ Kᴴ.col i = if a = i then Kᴴ.col i else 0)
    (a i : C) :
    let D := fieldPacketDecoder J K scalar
    passageBlock (successiveCarrierPassage L R) a i *ᵥ Dᴴ.col i = if a = i then Dᴴ.col i else 0 := by
  intro D
  have copyRead : Dᴴ = star scalar • checkerboardEncoderCopyProduct Jᴴ Kᴴ := by
    simp only [D,fieldPacketDecoder,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_conjTranspose,checkerboardEncoderCopyProduct]
  have column : Dᴴ.col i = star scalar • (checkerboardEncoderCopyProduct Jᴴ Kᴴ).col i :=
    congrArg (fun M : Matrix (X × Y) C ℂ => M.col i) copyRead
  rw [column,Matrix.mulVec_smul]
  funext ⟨x,y⟩
  simp only [passageBlock_successiveCarrierPassage,Matrix.sum_mulVec,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,ownBlock_entry,left]
  rw [Finset.sum_eq_single i]
  · rw [right]
    by_cases same : a = i
    · subst a
      simp [checkerboardEncoderCopyProduct_apply,Matrix.col_apply]
    · simp [same]
  · intro b _ off
    simp [off]
  · simp

omit [Fintype Y] in
/-- A copied original class basis point fixes the adjoint column
of its physical phased chart, with the original phase intact. -/
theorem phasedClassChart_ownMatching_of_copiedBasis [DecidableEq X]
    (label : C → X) (width : ℕ) (phase : C → ℂ)
    (W : Matrix (X × C) (C × X) ℂ)
    (point : ∀ i, W *ᵥ Pi.single (i,label i) 1 = Pi.single (label i,i) 1)
    (a i : C) :
    let J := phasedClassChart label width phase
    passageBlock W a i *ᵥ Jᴴ.col i = if a = i then Jᴴ.col i else 0 := by
  intro J
  let single : X → ℂ := Pi.single (label i) 1
  let scalar := star ((balancedCopyScale width)⁻¹ * phase i)
  have column : Jᴴ.col i = scalar • single := by
    funext j
    change star (phasedClassChart label width phase i j) = _
    by_cases same : label i = j
    · subst j
      simp [phasedClassChart,scalar,single]
    · simp [phasedClassChart,same,Ne.symm same,single]
  have read : passageBlock W a i *ᵥ single = if a = i then single else 0 := by
    funext j
    have entry := congrFun (point i) (j,a)
    rw [Matrix.mulVec_single_one] at entry
    simp only [single,Matrix.mulVec_single_one,Matrix.col_apply,passageBlock]
    rw [show W (j,a) (i,label i) = (Pi.single (label i,i) (1 : ℂ) : X × C → ℂ) (j,a) from entry]
    by_cases same : a = i <;> simp [Pi.single_apply,same]
  rw [column,Matrix.mulVec_smul,read]
  split <;> simp

end SymPlGH.CopyPartition
