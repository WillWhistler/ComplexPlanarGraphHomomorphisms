module

public import SymPlGH.Problem.Ordinary.OrdinaryCodePairCut

/-!
# The normalized ordinary code multiplication

The two input projections and the output projection restrict the
literal matrix-host product. Orthogonality of the physical atoms
gives the normalized COPY read in the same numbered pair chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.PlacedUniformCodeModel

open SymPlGH
open SymPlGH.TwoSorted (codePairInclusion codePairInclusion_one matrixHostProductMatrix
  matrixHostProductMatrix_mulVec matrixHostPairEntries)
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]
  {L : OrderedTensorLibrary C K} {embed : K →+* ℂ} (D : PlacedUniformCodeModel L embed)

local notation "Atom" => Fin D.split.blockCount
local notation "J[" a "]" => ordinaryCodeAtomChart D.split a
local notation "α[" a "]" => ordinaryCodeAtomLength D.split a

/-- The same normalized atom columns in the original adjacent
pair numbering. -/
def numberedAtomChart (a₀ : Atom) : Matrix (C × C) Atom ℂ :=
  Matrix.of fun p a => (α[a₀])⁻¹ * D.split.codeAtom a p.1 p.2

/-- The numbered atom chart is an isometry. -/
theorem numberedAtomChart_isometric (a₀ : Atom) :
    (D.numberedAtomChart a₀)ᴴ * D.numberedAtomChart a₀ = 1 :=
  ordinaryPairChart_isometric _ (D.chart_isometry a₀)

private def numberedCopy (S : CodeDiagramSeed Atom) : Matrix Atom (Atom × Atom) ℂ :=
  S.mul.submatrix (Equiv.funUnique (Fin 1) Atom).symm (finTwoArrowEquiv Atom).symm

private theorem numberedCopy_apply (S : CodeDiagramSeed Atom)
    (copyRead : CodeDiagramWord.CopyRead S) (x a b : Atom) :
    numberedCopy D S x (a, b) = if a = x ∧ b = x then 1 else 0 := by
  let e := (Equiv.funUnique (Fin 1) Atom).symm
  have pins : (finTwoArrowEquiv Atom).symm (a,b) = Fin.append (e a) (e b) := by
    funext j
    fin_cases j <;> rfl
  change S.mul (e x) ((finTwoArrowEquiv Atom).symm (a,b)) = _
  rw [pins, copyRead]
  simp only [e.injective.eq_iff]

private theorem matrixHostProduct_atomChart (a₀ : Atom) (S : CodeDiagramSeed Atom)
    (copyRead : CodeDiagramWord.CopyRead S) :
    let B := D.numberedAtomChart a₀
    (matrixHostProductMatrix : Matrix (C × C) ((C × C) × (C × C)) ℂ) * (B ⊗ₖ B) =
      (α[a₀])⁻¹ • (B * numberedCopy D S) := by
  let B := D.numberedAtomChart a₀
  let α := α[a₀]
  let P := D.split.codeAtom
  let M : Matrix (C × C) ((C × C) × (C × C)) ℂ := matrixHostProductMatrix
  ext p ⟨a,b⟩
  have column : (B ⊗ₖ B).col (a,b) = matrixHostPairEntries (α⁻¹ • P a) (α⁻¹ • P b) := rfl
  have value := congrFun (matrixHostProductMatrix_mulVec (α⁻¹ • P a) (α⁻¹ • P b)) p
  rw [← column] at value
  change (M * (B ⊗ₖ B)) p (a,b) = entries ((α⁻¹ • P a) * (α⁻¹ • P b)) p at value
  have copied : (B * numberedCopy D S) p (a,b) = if a = b then B p a else 0 := by
    rw [Matrix.mul_apply]
    simp only [numberedCopy_apply D S copyRead, mul_ite, mul_zero, mul_one]
    by_cases same : a = b
    · subst b
      simp
    · have off (i : Atom) : ¬(a = i ∧ b = i) := fun h => same (h.1.trans h.2.symm)
      simp [same, off]
  change (M * (B ⊗ₖ B)) p (a,b) = α⁻¹ * (B * numberedCopy D S) p (a,b)
  rw [value, copied, Matrix.smul_mul, Matrix.mul_smul, smul_smul, D.split.codeAtom_mul]
  by_cases same : a = b
  · rw [ite_eq_left same, ite_eq_left same]
    exact mul_assoc _ _ _
  · simp only [ite_eq_right same, smul_zero, mul_zero, entries, Matrix.zero_apply]

/-- The ordinary COPY table is the rescaled host product
compressed by the normalized original atom columns. -/
theorem numberedAtomChart_productRead (a₀ : Atom) (S : CodeDiagramSeed Atom)
    (copyRead : CodeDiagramWord.CopyRead S) :
    let J := D.numberedAtomChart a₀
    S.mul.submatrix (Equiv.funUnique (Fin 1) Atom).symm (finTwoArrowEquiv Atom).symm =
      α[a₀] • (Jᴴ * ((matrixHostProductMatrix : Matrix (C × C) ((C × C) × (C × C)) ℂ) * (J ⊗ₖ J))) := by
  intro J
  have live : α[a₀] ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast D.split.size_pos a₀)).ne'
  change numberedCopy D S = _
  rw [D.matrixHostProduct_atomChart a₀ S copyRead, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ live, one_smul, ← Matrix.mul_assoc, D.numberedAtomChart_isometric, Matrix.one_mul]

end SymPlGH.PlacedUniformCodeModel

namespace SymPlGH.OrdinaryUniformCodeModel

open SymPlGH
open SymPlGH.TwoSorted (codePairInclusion matrixHostProductMatrix)
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]
  {tables : Set (Matrix C C K)} {embed : K →+* ℂ} (D : OrdinaryUniformCodeModel tables embed)

local notation "Atom" => Fin D.split.blockCount
local notation "J[" a "]" => ordinaryCodeAtomChart D.split a
local notation "α[" a "]" => ordinaryCodeAtomLength D.split a

/-- The numbered atom chart of the ordinary uniform code model. -/
def numberedAtomChart (a₀ : Atom) : Matrix (C × C) Atom ℂ :=
  PlacedUniformCodeModel.numberedAtomChart D a₀

/-- The numbered atom chart is an isometry. -/
theorem numberedAtomChart_isometric (a₀ : Atom) :
    (D.numberedAtomChart a₀)ᴴ * D.numberedAtomChart a₀ = 1 :=
  PlacedUniformCodeModel.numberedAtomChart_isometric D a₀

/-- The code product reads, in the atom chart, the conjugated matrix host product. -/
theorem numberedAtomChart_productRead (a₀ : Atom) (S : CodeDiagramSeed Atom)
    (copyRead : CodeDiagramWord.CopyRead S) :
    let J := D.numberedAtomChart a₀
    S.mul.submatrix (Equiv.funUnique (Fin 1) Atom).symm (finTwoArrowEquiv Atom).symm =
      α[a₀] • (Jᴴ * ((matrixHostProductMatrix : Matrix (C × C) ((C × C) × (C × C)) ℂ) * (J ⊗ₖ J))) :=
  PlacedUniformCodeModel.numberedAtomChart_productRead D a₀ S copyRead

end SymPlGH.OrdinaryUniformCodeModel
