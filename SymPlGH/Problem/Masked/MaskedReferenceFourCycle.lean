module

public import SymPlGH.Problem.Masked.MaskedFineFourCycle
public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages
public import SymPlGH.Core.FiveRailExchangeLaws

/-!
# The four-cycle on its original mask

The reference class uses its original column coordinates.
In those coordinates the restricted four-cycle is the
Hadamard crossing of the reference column factor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering H S} (F : MaskedDoubleHadamardForm C)

namespace MaskedHadamardClassNumbering

/-- Include the columns of the original mask in their reference class order. -/
def referenceMaskInclusion (C : MaskedHadamardClassNumbering H S) : Matrix (Fin q) S ℂ :=
  Matrix.of fun x s => if C.column x = (C.referenceClass,s) then 1 else 0

/-- The reference mask inclusion has entry 1 at `(x, s)` when `x` is the column labelled by the
    reference class and `s`, and 0 otherwise. -/
theorem referenceMaskInclusion_apply (C : MaskedHadamardClassNumbering H S) (x : Fin q) (s : S) :
    C.referenceMaskInclusion x s = if x = C.column.symm (C.referenceClass,s) then 1 else 0 := by
  simp only [referenceMaskInclusion,Matrix.of_apply,Equiv.eq_symm_apply]

/-- The reference mask inclusion is an isometry. -/
theorem referenceMaskInclusion_isometry (C : MaskedHadamardClassNumbering H S) :
    C.referenceMaskInclusionᴴ * C.referenceMaskInclusion = 1 := by
  ext a b
  rw [Matrix.mul_apply,Finset.sum_eq_single (C.column.symm (C.referenceClass,a))]
  · simp [Matrix.conjTranspose_apply,referenceMaskInclusion_apply,Matrix.one_apply]
  · intro i _ h
    simp [Matrix.conjTranspose_apply,referenceMaskInclusion_apply,h]
  · simp

end MaskedHadamardClassNumbering

namespace MaskedDoubleHadamardForm

/-- Restricting the right carrier to the original mask keeps
its full range. The read is the crossing of the selected
column factor, with the fine number on the left rail. -/
theorem fineFourCycle_referenceMask_slide :
    let J := C.referenceMaskInclusion
    let I := (1 : Matrix S S ℂ)
    let S₀ := checkerboardSourceCrossing (F.columnFactor C.referenceClass)ᵀ
    F.fineFourCycle * (I ⊗ₖ J) = (J ⊗ₖ I) * S₀ := by
  intro J I S₀
  rw [matrixCarrierNaturality_iff_block]
  intro a b
  ext z y
  let k := C.column.symm (C.referenceClass,y)
  have readL : (passageBlock F.fineFourCycle a b * J) z y = passageBlock F.fineFourCycle a b z k := by
    simp [Matrix.mul_apply,J,MaskedHadamardClassNumbering.referenceMaskInclusion_apply,mul_ite,k]
  have readR : (J * passageBlock S₀ a b) z y =
      if (C.column z).1 = C.referenceClass then passageBlock S₀ a b (C.column z).2 y else 0 := by
    have read (i : S) : J z i = if (C.column z).1 = C.referenceClass ∧ (C.column z).2 = i then 1 else 0 := by
      change (if C.column z = (C.referenceClass,i) then (1 : ℂ) else 0) = _
      exact if_congr Prod.ext_iff rfl rfl
    by_cases h : (C.column z).1 = C.referenceClass <;>
      simp [Matrix.mul_apply,read,h,ite_mul]
  have coord : C.column k = (C.referenceClass,y) := C.column.apply_symm_apply _
  rw [readL,readR]
  by_cases h : (C.column z).1 = C.referenceClass
  · simp only [passageBlock,fineFourCycle,Matrix.of_apply,coord,h,ite_true,S₀,
      checkerboardSourceCrossing,checkerboardEncoderPhase_apply,Matrix.transpose_apply,star_mul,star_star]
    ring
  · simp [passageBlock,fineFourCycle,coord,h]

/-- Both strands of the reference block have their original magic
array of rank-one projections, hence their COPY and unit laws. -/
theorem referenceCrossing_blocks :
    let A := F.columnFactor C.referenceClass
    let W := checkerboardSourceCrossing Aᵀ
    CheckerboardBlockProjections W ∧ CheckerboardBlockProjections (secondProbeExchange W) := by
  intro A W
  let _ : Nonempty S := ⟨C.anchor⟩
  have state : secondProbeExchange W = checkerboardSourceCrossing A := by
    ext ⟨z,u⟩ ⟨v,y⟩
    simp only [W,secondProbeExchange,Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,
      checkerboardSourceCrossing, checkerboardEncoderPhase_apply, Matrix.of_apply, Matrix.transpose_apply, star_mul,
          star_star]
    ring
  exact ⟨checkerboardSourceCrossing_blocks (F.columnHadamard C.referenceClass).transpose,
    state.symm ▸ checkerboardSourceCrossing_blocks (F.columnHadamard C.referenceClass)⟩

end MaskedDoubleHadamardForm
end SymPlGH.TwoSorted
