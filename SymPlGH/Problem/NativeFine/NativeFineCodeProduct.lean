module

public import SymPlGH.Core.UniformSplitAtomChart
public import SymPlGH.Problem.NativeFine.NativeFineMatrixHost

/-!
# COPY on the normalized fine code

Compress the paid physical matrix multiplication with the same
commutant projection at all three cuts. Orthogonality of the
original atoms gives the coefficient product and its exact price.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {E : Matrix (I × I) (I × I) ℂ}

/-- Matrix multiplication on two normalized atoms is coordinate
multiplication divided by the common atom length. -/
theorem normalizedFineCodeMultiplication_read (D : SplitExpectationModel I E)
    (root : Fin D.blockCount) :
    let B := D.uniformAtomChart root
    matrixHostProductMatrix * (B ⊗ₖ B) =
      (D.atomColumnLength root)⁻¹ • (B * (coordinateCopy (C := Fin D.blockCount))ᴴ) := by
  intro B
  let α := D.atomColumnLength root
  let Δ := coordinateCopy (C := Fin D.blockCount)
  let A (a : Fin D.blockCount) := α⁻¹ • D.codeAtom a
  ext p ⟨a,b⟩
  have column : (B ⊗ₖ B).col (a,b) = matrixHostPairEntries (A a) (A b) := rfl
  have sameCopy :
      (B * Δᴴ) p (a,b) = if a = b then B p a else 0 := by
    change (∑ c : Fin D.blockCount, B p c * star (Δ (a,b) c)) = _
    by_cases same : a = b
    · subst b
      simp [Δ,coordinateCopy]
    · simp only [same,ite_false,Δ,coordinateCopy,apply_ite star,star_one,star_zero]
      apply Finset.sum_eq_zero
      intro c _
      have no : ¬ (a = c ∧ b = c) := fun h => same (h.1.trans h.2.symm)
      simp [no]
  change (matrixHostProductMatrix *ᵥ (B ⊗ₖ B).col (a,b)) p =
    α⁻¹ * (B * Δᴴ) p (a,b)
  rw [column,matrixHostProductMatrix_mulVec,sameCopy]
  have read : (A a * A b) = (α⁻¹ * α⁻¹) • (if a = b then D.codeAtom a else 0) := by
    simp only [A,Matrix.smul_mul,Matrix.mul_smul,smul_smul,D.codeAtom_mul]
  rw [read]
  by_cases same : a = b
  · rw [ite_eq_left same, ite_eq_left same]
    change (α⁻¹ * α⁻¹) * D.codeAtom a p.1 p.2 = α⁻¹ * (α⁻¹ * D.codeAtom a p.1 p.2)
    exact mul_assoc _ _ _
  · simp only [same,ite_false,smul_zero,entries,Matrix.zero_apply,mul_zero]

namespace ResiduePalette

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

local notation "Colour" => Fin l ⊕ Fin r
local notation "emb" => P.field.complexEmbedding
local notation "word" => neutralChannelWord side

private theorem zeroAppend (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

end ResiduePalette

end SymPlGH.TwoSorted
