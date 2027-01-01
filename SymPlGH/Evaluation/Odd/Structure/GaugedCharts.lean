module

public import SymPlGH.Evaluation.Odd.Structure.DoubleHadamard
public import SymPlGH.Evaluation.Odd.Structure.MagicBlocks

/-!
# The gauged S-form of a class chart (Section 15)

Theorem 15.9, Corollary 15.10 and Theorem 15.11 (the gauge is a diagonal unitary on the rows, a coordinate
change only).

For a double Hadamard form of `H` with anchor column `j₀ ∈ S`, the dephased core
`H'(a,j) = conj H(a,j₀) H(a,j)` (the chart of Theorem 15.9) has the S-form with
`K_λ = rowFactor λ`, `A_J = columnFactor J` and `K_λ(r,J₀) = 1`; it satisfies the
hypotheses `SForm.Gauged` of MagicBlocks, so the magic blocks, the fixed corner and the left
blocks apply to it. `H = D_g H'` with `D_g = diag(H(a,j₀))` unitary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.Evaluation.Odd.Structure
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- The dephased core `H'(a,j) = conj H(a,j₀) H(a,j)` (the chart of Theorem 15.9). -/
def dephased (C : MaskedHadamardClassNumbering H S) : Matrix I I ℂ :=
  Matrix.of fun a j => conj (H a C.anchor.val) * H a j

/-- A Hadamard matrix is its anchor column times its dephased form. -/
theorem dephased_gauge (hadamard : H.IsHadamard) (a j : I) :
    H a j = H a C.anchor.val * dephased C a j := by
  have u : H a C.anchor.val * conj (H a C.anchor.val) = 1 :=
    Unitary.mul_star_self_of_mem (hadamard.apply_mem a C.anchor.val)
  rw [dephased,of_apply,← mul_assoc,u,one_mul]

/-- The S-form of the dephased core, in the gauge `K_λ(r,J₀) = 1`. -/
def gaugedSForm (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) :
    SForm ((dephased C).submatrix (rowIndex C).symm C.column.symm) where
  K := F.rowFactor
  A := F.columnFactor
  factor l r J s := by
    have read := F.exactValue ((rowIndex C).symm (l,r)) (C.column.symm (J,s))
    have rowRead : C.row ((rowIndex C).symm (l,r)) = (r,l) := by simp [rowIndex]
    rw [rowRead,Equiv.apply_symm_apply] at read
    simp only [submatrix_apply,dephased,of_apply]
    have u : conj (H ((rowIndex C).symm (l,r)) C.anchor.val) * H ((rowIndex C).symm (l,r)) C.anchor.val = 1 :=
      Unitary.star_mul_self_of_mem (hadamard.apply_mem _ C.anchor.val)
    rw [read,← mul_assoc,← mul_assoc,u,one_mul]
  rowK l := by rw [(F.rowHadamard l).mul_conjTranspose,Fintype.card_fin]
  colK l := by rw [(F.rowHadamard l).conjTranspose_mul,Fintype.card_fin]
  rowA J := by rw [(F.columnHadamard J).mul_conjTranspose]

/-- The gauged S-form satisfies the hypotheses of MagicBlocks with `J₀` the reference class
`S`. -/
theorem gaugedSForm_gauged (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) :
    (F.gaugedSForm hadamard).Gauged C.referenceClass where
  unitK l r J := Unitary.mul_star_self_of_mem ((F.rowHadamard l).apply_mem r J)
  colA J := by
    change (F.columnFactor J)ᴴ * F.columnFactor J = _
    rw [(F.columnHadamard J).conjTranspose_mul]
  squareK := rfl
  squareA := rfl
  gauge l r := F.anchor l r

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm
