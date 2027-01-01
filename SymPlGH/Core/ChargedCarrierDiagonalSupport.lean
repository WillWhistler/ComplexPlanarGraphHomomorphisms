module

public import SymPlGH.Core.CarrierSquareSupport
public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndDiagonal
public import SymPlGH.Core.DoubleHadamardNeutralPassage
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.SupportedCarrierWordPassage

/-!
# The support array after diagonal carrier restriction

The diagonal COPY reads the same carrier colour on both rails.
The consecutive passage therefore squares each code block. A
unitary passage preserving that diagonal supplies the column sum
for the squared code blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix Kronecker

variable {X D : Type} [Fintype X] [Fintype D] [DecidableEq X] [DecidableEq D]

section OrderedFlips

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- A literal carrier basis point on each rail remains fixed
when the code visits the two rails in order. -/
theorem successiveCarrierPassage_copiedPoint
    (A : Matrix (X × D) (D × X) ℂ) (B : Matrix (Y × D) (D × Y) ℂ)
    (a : X) (b : Y)
    (left : ∀ j i x, A (x,j) (i,a) = if j = i ∧ x = a then 1 else 0)
    (right : ∀ j i y, B (y,j) (i,b) = if j = i ∧ y = b then 1 else 0)
    (j i : D) :
    passageBlock (successiveCarrierPassage A B) j i *ᵥ Pi.single (a,b) 1 =
      if j = i then Pi.single (a,b) 1 else 0 := by
  classical
  rw [Matrix.mulVec_single_one]
  funext ⟨x,y⟩
  change successiveCarrierPassage A B ((x,y),j) (i,(a,b)) = _
  rw [successiveCarrierPassage_apply,Finset.sum_eq_single i]
  · rw [left,right]
    by_cases same : j = i
    · subst j
      by_cases hx : x = a
      · subst x
        by_cases hy : y = b
        · subst y
          simp
        · simp [hy]
      · simp [hx]
    · simp [same]
  · intro k _ off
    rw [left,ite_eq_right (fun h => off h.1),zero_mul]
  · simp

omit [Fintype X] [Fintype Y] [DecidableEq D] in
/-- Two ordered passages each fixing the code unit also fix it
on the full pair of carrier rails. -/
theorem successiveCarrierPassage_inputSum
    (A : Matrix (X × D) (D × X) ℂ) (B : Matrix (Y × D) (D × Y) ℂ)
    (left : ∀ j, ∑ i, passageBlock A j i = 1)
    (right : ∀ j, ∑ i, passageBlock B j i = 1) (j : D) :
    ∑ i, passageBlock (successiveCarrierPassage A B) j i = 1 := by
  ext ⟨x,y⟩ ⟨a,b⟩
  simp only [Matrix.sum_apply,passageBlock_successiveCarrierPassage,Matrix.kronecker_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Matrix.sum_apply, left, ← Finset.mul_sum, right]
  exact congrFun (congrFun Matrix.one_kronecker_one (x,y)) (a,b)

end OrderedFlips

private theorem column_grams (P : Matrix (X × D) (D × X) ℂ) (iso : Pᴴ * P = 1) (b : X) :
    (∑ a, (carrierCodePassageBlock P a b)ᴴ * carrierCodePassageBlock P a b) = 1 := by
  ext i j
  have read := congrFun (congrFun iso (i,b)) (j,b)
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Prod.mk.injEq,and_true,
    Fintype.sum_prod_type,Matrix.sum_apply,carrierCodePassageBlock,Matrix.submatrix_apply] using read

private theorem row_grams (P : Matrix (X × D) (D × X) ℂ) (coiso : P * Pᴴ = 1) (a : X) :
    (∑ b, carrierCodePassageBlock P a b * (carrierCodePassageBlock P a b)ᴴ) = 1 := by
  ext i j
  have read := congrFun (congrFun coiso (a,i)) (a,j)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Prod.mk.injEq,true_and,
    Fintype.sum_prod_type] at read
  rw [Finset.sum_comm] at read
  simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    carrierCodePassageBlock,Matrix.submatrix_apply,Matrix.one_apply] using read

omit [Fintype D] [DecidableEq D] in
private theorem copyCompress_entry (B : Matrix (X × X) (X × X) ℂ) (a b : X) :
    ((coordinateCopy (C := X))ᴴ * B * (coordinateCopy (C := X))) a b = B (a,a) (b,b) := by
  have left (x : X × X) : ((coordinateCopy (C := X))ᴴ * B) a x = B (a,a) x := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,coordinateCopy,apply_ite,star_one,star_zero,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Matrix.mul_apply]
  simp only [left,coordinateCopy,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

omit [DecidableEq D] in
/-- Both carrier rails are equal on a copied colour, so the
restricted passage has the ordinary square of each code block. -/
theorem diagonalCarrierSquare_block (P : Matrix (X × D) (D × X) ℂ) (a b : X) :
    carrierCodePassageBlock (restrictProbePassage coordinateCopy (successiveCarrierPassage P P)) a b =
      carrierCodePassageBlock P a b * carrierCodePassageBlock P a b := by
  ext j i
  change passageBlock (restrictProbePassage coordinateCopy (successiveCarrierPassage P P)) j i a b = _
  rw [restrictProbePassage_block,copyCompress_entry]
  change successiveCarrierPassage P P ((a,a),j) (i,(b,b)) = _
  rw [successiveCarrierPassage_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun k _ => mul_comm (P (a,k) (i,b)) (P (a,j) (k,b)))

/-- A unitary passage whose individual coefficient squares keep
their Gram matrices already has normal blocks and magic supports. -/
theorem carrierSupport_of_unchangedSquareGrams (P : Matrix (X × D) (D × X) ℂ)
    (iso : Pᴴ * P = 1) (coiso : P * Pᴴ = 1)
    (square : ∀ a b, let M := carrierCodePassageBlock P a b
      (M*M)ᴴ * (M*M) = Mᴴ * M) :
    let M := carrierCodePassageBlock P
    (∀ a b, (M a b)ᴴ * M a b = M a b * (M a b)ᴴ) ∧
      CheckerboardBlockProjections (carrierSupportPassage M) := by
  apply carrierSupportPassage_of_square _ (column_grams P iso) (row_grams P coiso)
  intro b
  simp only [square]
  exact column_grams P iso b

/-- Preservation of the actual copied diagonal gives the normal
block Grams and their magic array at the original carrier cut. -/
theorem carrierSupport_of_diagonalCommute (P : Matrix (X × D) (D × X) ℂ)
    (iso : Pᴴ * P = 1) (coiso : P * Pᴴ = 1)
    (preserves : let W := successiveCarrierPassage P P
      W * ((1 : Matrix D D ℂ) ⊗ₖ (pairProjection (C := X))) =
        ((pairProjection (C := X)) ⊗ₖ (1 : Matrix D D ℂ)) * W) :
    (∀ a b, (carrierCodePassageBlock P a b)ᴴ * carrierCodePassageBlock P a b =
      carrierCodePassageBlock P a b * (carrierCodePassageBlock P a b)ᴴ) ∧
      CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock P)) := by
  let W := successiveCarrierPassage P P
  have squareIso := successiveCarrierPassage_unitary P P iso coiso iso coiso
  let Δ : Matrix (X × X) X ℂ := coordinateCopy
  have kept : W * ((1 : Matrix D D ℂ) ⊗ₖ (Δ * Δᴴ)) =
      ((Δ * Δᴴ) ⊗ₖ (1 : Matrix D D ℂ)) * W := by
    rw [show Δ * Δᴴ = (pairProjection (C := X)) from coordinateCopy_mul_adjoint]
    exact preserves
  have diagonalIso := restrictProbePassage_unitary_of_projection W Δ coordinateCopy_isometry squareIso.1 kept
  apply carrierSupportPassage_of_square (carrierCodePassageBlock P) (column_grams P iso) (row_grams P coiso)
  intro b
  have sum := column_grams (restrictProbePassage coordinateCopy W) diagonalIso.1 b
  simpa only [W,Δ,diagonalCarrierSquare_block] using sum

end SymPlGH.CopyPartition
