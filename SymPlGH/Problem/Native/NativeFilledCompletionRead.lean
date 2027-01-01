module

public import SymPlGH.Problem.Native.NativeFilledReaderOwnPassage
public import SymPlGH.Problem.Marked.MarkedFilledCompletionCut
public import SymPlGH.Problem.Native.NativeFilledReaderInput

/-!
# Read the marked completion on its original two host sites
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
  {side : Bool} {word : Fin n → Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} {pass : Matrix (X × I) (I × X) ℂ} {ψ : X → ℂ}

local notation "Colour" => Fin l ⊕ Fin r
local notation "N" => (filledReaderFactor pass ψ)ᵀ
local notation "pins" => physicalChannelNumbering colour

namespace NativeBankShoreData.FilledReaderCurrent

variable {C : NativeUniformCodeModel R side colour embed} {D : NativeBankShoreData C}
  (F : D.FilledReaderCurrent pass ψ)

local notation "W" => F.placed.representative
local notation "α" => C.codeAtomLength D.root

omit [Fintype Y] in
/-- The rotated original response reads the occupied inverse
completion after a single common atom-length normalization. -/
theorem completion_ambient_table : N = α • (F.completionTable * F.completionInverseChartᴴ) := by
  have live := C.atomChartLength_live D.root
  ext u ⟨x,z⟩
  change filledReaderKraus pass ψ u z x = (α • (F.completionTable * F.completionInverseChartᴴ)) u (x,z)
  rw [F.reader_inCommonAtoms u]
  have entry (a : Fin C.split.blockCount) : F.completionInverseChartᴴ a (x,z) =
      α⁻¹ * (W * C.split.codeAtom a) z x := by
    change star (star (C.carriedAtomProbeChart W D.root (z,x) a)) = _
    rw [star_star,C.carriedAtomProbeChart_entry]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply (M := F.completionTable),
    entry,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_left_comm (F.completionTable u a),← mul_assoc, mul_inv_cancel₀ live,one_mul]

omit [Fintype Y] in
/-- Compare the original coefficient scaling on the selected
inverse's actual occupied columns, with its measured root unchanged. -/
theorem completion_ambient_on_inverse (K : Matrix (I × I) (Fin C.split.blockCount) ℂ)
    (U : Matrix (Fin C.split.blockCount) (Fin C.split.blockCount) ℂ)
    (pair : K * U = F.completionInverseChart) (iso : Kᴴ * K = 1) :
    N * K = α • (F.completionTable * Uᴴ) := by
  rw [F.completion_ambient_table,← pair,Matrix.conjTranspose_mul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc,iso,Matrix.mul_one]

end NativeBankShoreData.FilledReaderCurrent
end SymPlGH.TwoSorted
