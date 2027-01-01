module

public import SymPlGH.Problem.Native.NativeFilledCompletionRead
public import SymPlGH.Core.TransparentReaderInverseCable

/-!
# The transparent completion satisfies the original opposite passage
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData.FilledReaderCurrent

open SymPlGH CopyPartition
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} {D : NativeBankShoreData C}
  {pass : Matrix (X × I) (I × X) ℂ} {ψ : X → ℂ} (F : D.FilledReaderCurrent pass ψ)

local notation "W" => F.placed.representative
local notation "α" => C.codeAtomLength D.root
local notation "J" => C.carriedAtomProbeChart W D.root
local notation "Id" => (1 : Matrix Z Z ℂ)

omit [Fintype Z] in
private theorem filledReaderMap_factor : filledReaderMap pass ψ = J * (α • F.completionTableᵀ) := by
  ext ⟨z,x⟩ u
  have original := congrArg (fun M : Matrix X (I × I) ℂ => M u (x,z)) F.completion_ambient_table
  change filledReaderKraus pass ψ u z x = (α • (F.completionTable * F.completionInverseChartᴴ)) u (x,z) at original
  change filledReaderKraus pass ψ u z x = (J * (α • F.completionTableᵀ)) (z,x) u
  rw [original,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply (M := F.completionTable),Matrix.mul_apply (M := J),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have entry : F.completionInverseChartᴴ a (x,z) = J (z,x) a := star_star _
  rw [entry, Matrix.smul_apply,smul_eq_mul,Matrix.transpose_apply]
  ring

variable [DecidableEq Z] [DecidableEq X]

/-- The completion of a state transparent for the opposite
strand intertwines the exact equal-source cable on its inverse.
Both physical strands use the same original source crossing. -/
theorem completionOppositePassage_natural
    (opposite : Matrix (X × Z) (Z × X) ℂ) (s : Matrix (Z × I) (I × Z) ℂ)
    (cube : MatrixPassNatural (successiveCablePassage pass opposite) (successiveCablePassage opposite pass) s)
    (transparent : ∀ y x, passageBlock opposite y x *ᵥ ψ = if y = x then ψ else 0)
    (inverse : s * sᴴ = 1) (hermitian : ∀ y x, (passageBlock sᴴ y x).IsHermitian) :
    opposite * (Id ⊗ₖ F.completionTable) = (F.completionTable ⊗ₖ Id) *
      restrictProbePassage F.completionInverseChart (mixedProbePassage sᴴ sᴴ) := by
  have reader := filledReader_natural_of_transparentSourceCube opposite pass s ψ cube transparent inverse hermitian
  dsimp only at reader
  rw [F.filledReaderMap_factor] at reader
  have byMate := completion_natural_of_reader opposite (mixedProbePassage sᴴ sᴴ)
    J (C.carriedAtomProbeChart_isometry W F.placed.iso F.placed.coiso D.root)
    (α • F.completionTableᵀ) reader
  rw [Matrix.transpose_smul,Matrix.transpose_transpose,inverseChart_restrict_equalSourceCable sᴴ hermitian] at byMate
  apply smul_right_injective _ (C.atomChartLength_live D.root)
  simpa only [Matrix.kronecker_smul,Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul,
    completionInverseChart] using byMate

end SymPlGH.TwoSorted.NativeBankShoreData.FilledReaderCurrent
