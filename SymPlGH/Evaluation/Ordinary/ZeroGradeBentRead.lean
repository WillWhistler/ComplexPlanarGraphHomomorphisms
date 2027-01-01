module

public import SymPlGH.Evaluation.Ordinary.ZeroGradeMatrixBridge
public import SymPlGH.Evaluation.Ordinary.OddReads
public import SymPlGH.Evaluation.Ordinary.OddExtrasCentral

/-!
# The bent passage of a state as a generated state, and the reading of the passage through it

See Section 17: bending the two V ports of W into an adjacent pair gives
(W (x) I) Omega_V = sum over i of y_i (x) vec(W_i), which is fixed by I_Y (x) P_K. For a state `t`
of a word `Z` on the code alphabet, the passage `W = c (1 ⊗ t) ρ⁻¹` of the
strand bent by the cup of the strand is the bent passage `σ̃ = α (W ⊗ 1) Ω` (`bentPassage_eq`). When
the blocks of the passage lie in the code, the passage is read through it by the code reader:
`W = (1 ⊗ ρ_K) α (σ̃ ⊗ 1) λ⁻¹` (`passage_reads`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n)) (Z : Word Unit)

/-- **The passage of the strand past a state** `t` of `Z`, `W = c (1 ⊗ t) ρ⁻¹ : V → Z V`. -/
def passageState (t : Index (codeAlphabet D (codePK C)).dim Z → ℂ) :
    Matrix (Index (codeAlphabet D (codePK C)).dim Z × Fin n) (Fin n) ℂ :=
  wordCable D (codePK C) Z * (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
    Matrix.of fun z (_ : Unit) => t z) * (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ)

/-- **The bent passage** of a state `t` of `Z`: `σ̃(z, (i, j)) = W_z(i, j)`. -/
def bentPassage (t : Index (codeAlphabet D (codePK C)).dim Z → ℂ) :
    Matrix (Index (codeAlphabet D (codePK C)).dim Z × (Fin n × Fin n)) Unit ℂ :=
  Matrix.of fun p _ => blockState (wordCable D (codePK C) Z) t p

/-- The bent passage of a state has the entries of the word cable of `Z`. -/
theorem passageState_apply (t : Index (codeAlphabet D (codePK C)).dim Z → ℂ)
    (o : Index (codeAlphabet D (codePK C)).dim Z × Fin n) (e : Fin n) :
    passageState D C Z t o e = cableW (wordCable D (codePK C) Z) t o e := by
  rw [passageState, ofEquiv_adj, mul_ofEquiv]
  simp only [cableW, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, Matrix.one_apply, Matrix.of_apply, Equiv.prodUnique_symm_apply, id,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Fintype.sum_unique]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The bent passage is the passage bent by the cup of the strand. -/
theorem bentPassage_eq (t : Index (codeAlphabet D (codePK C)).dim Z → ℂ) :
    bentPassage D C Z t = ofEquiv (Equiv.prodAssoc (Index (codeAlphabet D (codePK C)).dim Z)
      (Fin n) (Fin n)) * ((passageState D C Z t ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        classDiag (n := n)) := by
  rw [ofEquiv_mul]
  ext ⟨z, i, j⟩ u
  simp only [bentPassage, blockState, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id,
    Matrix.kroneckerMap_apply, Matrix.one_apply, classDiag, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, passageState_apply]

/-- **The passage reads through the code** (for Lemma 17.16): when the blocks of the passage of `t`
lie in the code, `c (1 ⊗ t) ρ⁻¹ = (1 ⊗ ρ_K) α (σ̃ ⊗ 1) λ⁻¹`. -/
theorem passage_reads (t : Index (codeAlphabet D (codePK C)).dim Z → ℂ)
    (hW : ∀ z, cableBlock (wordCable D (codePK C) Z) t z ∈ C.code) :
    passageState D C Z t =
      ((1 : Matrix (Index (codeAlphabet D (codePK C)).dim Z)
        (Index (codeAlphabet D (codePK C)).dim Z) ℂ) ⊗ₖ codeReader C) *
        (ofEquiv (Equiv.prodAssoc (Index (codeAlphabet D (codePK C)).dim Z) (Fin n × Fin n) (Fin n)) *
          ((bentPassage D C Z t ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
            (ofEquiv (Equiv.uniqueProd (Fin n) Unit))ᴴ)) := by
  rw [ofEquiv_adj, mul_ofEquiv, ofEquiv_mul]
  ext ⟨z, e'⟩ e
  rw [passageState_apply, cableW_eq_reader C _ hW z e' e]
  simp only [bentPassage, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Equiv.uniqueProd_symm_apply, id,
    Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Fintype.sum_unique]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The bent passage is generated** whenever the state is, in any alphabet with extras. -/
theorem bentPassage_mem {E : Word Unit → Word Unit → Type}
    {te : ∀ {X Y : Word Unit}, E X Y → Mat (codeAlphabet D (codePK C)).dim X Y}
    (t : Index (codeAlphabet D (codePK C)).dim Z → ℂ)
    (hs : (Matrix.of fun z (_ : Unit) => t z : Mat (codeAlphabet D (codePK C)).dim .empty Z) ∈
      (Symmetric.extendAlphabet (codeAlphabet D (codePK C)) E te).homSpan .empty Z)
    (hc : (wordCable D (codePK C) Z : Mat (codeAlphabet D (codePK C)).dim
      (.tensor (.letter ()) Z) (.tensor Z (.letter ()))) ∈
        (codeAlphabet D (codePK C)).homSpan (.tensor (.letter ()) Z) (.tensor Z (.letter ()))) :
    (bentPassage D C Z t : Mat (codeAlphabet D (codePK C)).dim .empty (.tensor Z pair)) ∈
      (Symmetric.extendAlphabet (codeAlphabet D (codePK C)) E te).homSpan .empty (.tensor Z pair) := by
  set F := Symmetric.extendAlphabet (codeAlphabet D (codePK C)) E te
  rw [bentPassage_eq]
  unfold passageState
  have hρ := F.read_mem (.adjoint (.unitR (.letter ())))
  have hcd : (classDiag (n := n) : Mat F.dim .empty pair) ∈ F.homSpan .empty pair :=
    Symmetric.homSpan_le_extend _ _ (structural_mem D (codePK C) (classDiag_mem D))
  have hW := F.comp_mem (F.comp_mem hρ (F.tensor_mem (F.one_mem (.letter ())) hs))
    (Symmetric.homSpan_le_extend _ _ hc)
  exact F.comp_mem (F.comp_mem hcd (F.tensor_mem hW (F.one_mem (.letter ()))))
    (F.read_mem (.assoc Z (.letter ()) (.letter ())))

end SymPlGH.Evaluation.Ordinary
