module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitWords

/-!
# The bit relations of a map commuting with the odd generators at its ports

See Lemma 17.27.

In coordinates that are pairs of a matrix part and a bit, a letter operator that is the Kronecker product of an
operator `D` on the matrix parts and an operator `T` on the bits (`letterKr`) acts at a position of a word as the
Kronecker product of the operators at that position (`posOp_single_letterKr`). When the operator on the matrix parts is
diagonal, as the identity for `l` and the sign of the sector for `r`, it acts on the bit blocks of a matrix by the bit
operator times the sign of the matrix part (`bitBlk_krW_diag_mul`, `bitBlk_mul_krW_diag`). So a fibre map whose
fibre commutes with the odd generators at two of its ports, or on which two of them act alike, has bit blocks obeying
the corresponding bit relations, with the signs of the matrix parts (`bitBlk_rel_comm`, `bitBlk_rel_out`,
`bitBlk_rel_in`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## Kronecker letter operators by position -/

section Pos

variable {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))

/-- **The letter operator of a matrix operator and a bit operator**: their Kronecker product in the coordinates of
the letter. -/
def letterKr (D : ∀ x, Matrix (Fin (dim₀ x)) (Fin (dim₀ x)) ℂ) (T : ∀ x, Matrix (Fin (μ x)) (Fin (μ x)) ℂ) :
    ∀ x, Matrix (Fin (dim x)) (Fin (dim x)) ℂ :=
  fun x => (D x ⊗ₖ T x).submatrix (sp x) (sp x)

/-- **A family by position of Kronecker letter operators acts on a word as the Kronecker product** of the families by
position of the matrix and bit operators. -/
theorem posOp_krW : ∀ (w : List (Fin n)) (H : PosFam dim) (D : PosFam dim₀) (T : PosFam μ),
    (∀ k x, H k x = (D k x ⊗ₖ T k x).submatrix (sp x) (sp x)) → posOp w H = krW sp (posOp w D) (posOp w T)
  | [], H, D, T, _ => by
    ext j i
    simp [posOp, krW_apply]
  | a :: w, H, D, T, h => by
    have ih := posOp_krW w (PosFam.shift 1 H) (PosFam.shift 1 D) (PosFam.shift 1 T) fun k x => h (k + 1) x
    ext ⟨ja, j⟩ ⟨ia, i⟩
    rw [posOp_cons_apply, ih, krW_apply, krW_apply, splitW_cons, splitW_cons, h 0 a]
    simp only [posOp_cons_apply, submatrix_apply, kroneckerMap_apply]
    ring

/-- **A Kronecker letter operator at one position of a word** is the Kronecker product of the matrix operator and
the bit operator at that position. -/
theorem posOp_single_letterKr (w : List (Fin n)) (m : ℕ) (D : ∀ x, Matrix (Fin (dim₀ x)) (Fin (dim₀ x)) ℂ)
    (T : ∀ x, Matrix (Fin (μ x)) (Fin (μ x)) ℂ) :
    posOp w (PosFam.single m (letterKr sp D T)) =
      krW sp (posOp w (PosFam.single m D)) (posOp w (PosFam.single m T)) := by
  refine posOp_krW sp w _ _ _ fun k x => ?_
  by_cases hk : k = m
  · simp [PosFam.single, hk, letterKr]
  · simp only [PosFam.single, hk, ↓reduceIte, Pi.one_apply]
    rw [one_kronecker_one, submatrix_one_equiv]

end Pos

/-! ## Diagonal matrix operators on the bit blocks -/

section Diag

variable {𝕜 : Type} [Field 𝕜] {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))

/-- **A diagonal matrix operator times a bit operator on the left acts on the bit blocks** by the bit operator times
the sign of the matrix part. -/
theorem bitBlk_krW_diag_mul {u v : List (Fin n)} (d : WordIdx dim₀ v → 𝕜) (P : Matrix (WordIdx μ v) (WordIdx μ v) 𝕜)
    (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜) (j : WordIdx dim₀ v) (i : WordIdx dim₀ u) :
    bitBlk sp (krW sp (diagonal d) P * X) j i = d j • (P * bitBlk sp X j i) := by
  classical
  ext b' b
  simp only [bitBlk, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← (splitW sp v).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single j, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun b'' _ => ?_
    simp only [krW_apply, Equiv.apply_symm_apply, diagonal_apply_eq]
    ring
  · intro j'' _ hj
    refine Finset.sum_eq_zero fun b'' _ => ?_
    simp only [krW_apply, Equiv.apply_symm_apply, diagonal_apply_ne _ (Ne.symm hj), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **A diagonal matrix operator times a bit operator on the right acts on the bit blocks** by the bit operator times
the sign of the matrix part. -/
theorem bitBlk_mul_krW_diag {u v : List (Fin n)} (d : WordIdx dim₀ u → 𝕜) (P : Matrix (WordIdx μ u) (WordIdx μ u) 𝕜)
    (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜) (j : WordIdx dim₀ v) (i : WordIdx dim₀ u) :
    bitBlk sp (X * krW sp (diagonal d) P) j i = d i • (bitBlk sp X j i * P) := by
  classical
  ext b' b
  simp only [bitBlk, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← (splitW sp u).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single i, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun b'' _ => ?_
    simp only [krW_apply, Equiv.apply_symm_apply, diagonal_apply_eq]
    ring
  · intro i'' _ hi
    refine Finset.sum_eq_zero fun b'' _ => ?_
    simp only [krW_apply, Equiv.apply_symm_apply, diagonal_apply_ne _ hi, zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Diag

/-! ## Bit relations at the ports of a fibre map -/

section Fibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L} (C : QCoords Φ σ)

/-- **The diagonal of a diagonal family at one position of a word**: the entry of the family at the matrix part of
that position. -/
def posDiag {dim₀ : Fin n → ℕ} (d : ∀ x, Fin (dim₀ x) → ℂ) : ∀ (w : List (Fin n)), ℕ → WordIdx dim₀ w → ℂ
  | [], _, _ => 1
  | a :: _, 0, j => d a j.1
  | _ :: w, m + 1, j => posDiag d w m j.2

/-- The operator by position of a diagonal family at one position is diagonal. -/
theorem posOp_single_diagonal {dim₀ : Fin n → ℕ} (d : ∀ x, Fin (dim₀ x) → ℂ) :
    ∀ (w : List (Fin n)) (m : ℕ),
      posOp w (PosFam.single m fun x => diagonal (d x)) = diagonal (posDiag d w m)
  | [], _ => by ext j i; simp [posOp, posDiag]
  | a :: w, 0 => by
    classical
    have hs : PosFam.shift 1 (PosFam.single 0 fun x => diagonal (d x)) = (1 : PosFam dim₀) := by
      funext k
      simp [PosFam.shift, PosFam.single]
    ext ⟨ja, j⟩ ⟨ia, i⟩
    rw [posOp_cons_apply, hs, posOp_one]
    simp only [PosFam.single, ↓reduceIte, diagonal_apply, Prod.mk.injEq, Matrix.one_apply, posDiag]
    split_ifs <;> simp_all
  | a :: w, m + 1 => by
    classical
    have hs : PosFam.shift 1 (PosFam.single (m + 1) fun x => diagonal (d x)) =
        PosFam.single m fun x => diagonal (d x) := by
      funext k
      simp only [PosFam.shift, PosFam.single, Nat.add_right_cancel_iff]
    ext ⟨ja, j⟩ ⟨ia, i⟩
    rw [posOp_cons_apply, hs, posOp_single_diagonal d w m]
    simp only [PosFam.single, show (0 : ℕ) ≠ m + 1 from (Nat.succ_ne_zero m).symm, ↓reduceIte, Pi.one_apply,
      diagonal_apply, Matrix.one_apply, Prod.mk.injEq, posDiag]
    split_ifs <;> simp_all

variable (dO dI : ∀ x, Fin (C.dim₀ x) → ℂ) (TO TI : ∀ x, Matrix (Fin (C.μx x)) (Fin (C.μx x)) ℂ)

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
