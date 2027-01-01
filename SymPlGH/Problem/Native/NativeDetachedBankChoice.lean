module

public import SymPlGH.Problem.Native.NativeDetachedBankRange
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Finite.FinitePowerTableCalibration
public import SymPlGH.Core.OnePortGramProjection
public import SymPlGH.Core.Matrix.MatrixIdempotentRankFactorization
public import SymPlGH.Core.Checkerboard.CheckerboardEncoderComparison
public import Mathlib.Tactic.FieldSimp
/-!
# Number the original occupied current by its norm test

The first equality in the finite bank locates the unique
nonzero reader range. The comparison uses the original
response even if its spatial unitary was found after rescaling.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition Matrix
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "bank" => ActualCurrentBank.numbering D.finiteHost

omit [Fintype I] [DecidableEq I] in
/-- The filled reader map is linear in the reader vector. -/
theorem filledReaderMap_smul (pass : Matrix (X × I) (I × X) ℂ) (ψ : X → ℂ) (a : ℂ) :
    filledReaderMap pass (a • ψ) = a • filledReaderMap pass ψ := by
  ext ⟨z,x⟩ u
  change (passageBlock pass z x *ᵥ (a • ψ)) u = a * (passageBlock pass z x *ᵥ ψ) u
  rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]

/-- The exact candidate comparison is invariant under the
nonzero normalization that constructs the spatial unitary. -/
theorem FilledReaderCurrent.occupiedProjector_fixes_original_iff
    {pass : Matrix (X × I) (I × X) ℂ} {ψ : X → ℂ} {a : ℂ} (live : a ≠ 0)
    (F : D.FilledReaderCurrent pass (a • ψ)) (b : D.Label) :
    b.selected.occupiedProjector * filledReaderMap pass ψ = filledReaderMap pass ψ ↔
      b = ActualCurrentBank.label F.placed := by
  have paid := F.occupiedProjector_fixes_iff_label b
  rw [filledReaderMap_smul,Matrix.mul_smul,(smul_right_injective (Matrix (I × I) X ℂ) live).eq_iff] at paid
  exact paid

end SymPlGH.TwoSorted.NativeBankShoreData
