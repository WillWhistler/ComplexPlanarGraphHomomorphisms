module

public import SymPlGH.Even.Support.BankMoves
public import SymPlGH.Even.Support.CurrentGates
public import SymPlGH.Problem.Native.NativeBankCodeRange
public import SymPlGH.Problem.Native.NativeSaturatedHalfBraid

/-!
# The own gate of a bank current

Section 14 (the own gate; the current on its own strand). For a current `x` of a bank and probe
placements `Ua`, `Ub` of a code through the
own strand at the two ends of its path, whose cables carry the COPY diagonal of the strand, the own passage
`F_rᴴ F_l` of the current passes the code: the gate square of the own passage and of the restriction to the carried
atoms of `x` of the mixed cable of `Ua`, `Ub`, from the passage of `Ua` to the passage of `Ub` (`bank_ownGate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData C₀)
  {b : ℕ} {probe : Fin b → Bool} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
  {J : Matrix (Fin b → Fin l ⊕ Fin r) Z ℂ}

/-- **The own gate of a bank current** (Section 14): the own passage of the current `x` and the
restriction to its carried atoms of the mixed cable of two probe placements `Ua`, `Ub` of a code through the own
strand, whose cables carry the COPY diagonal of the strand, braid from the passage of `Ua` to the passage of `Ub`. -/
theorem bank_ownGate (x : B.Label)
    (Ua Ub : NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side probe J)
    (diag_a : mixedProbePassage Ua.passage Ua.passage * ((1 : Matrix Z Z ℂ) ⊗ₖ coordinateCopy (C := I)) =
      (coordinateCopy (C := I) ⊗ₖ (1 : Matrix Z Z ℂ)) * Ua.passage)
    (diagB : mixedProbePassage Ub.passage Ub.passage * ((1 : Matrix Z Z ℂ) ⊗ₖ coordinateCopy (C := I)) =
      (coordinateCopy (C := I) ⊗ₖ (1 : Matrix Z Z ℂ)) * Ub.passage) :
    successiveCablePassage (ownPass D B x)
        (restrictProbePassage (C₀.carriedAtomProbeChart x.selected.representative B.root)
          (mixedProbePassage Ua.passage Ub.passage)) *
        (Ua.passage ⊗ₖ (1 : Matrix (Fin C₀.split.blockCount) (Fin C₀.split.blockCount) ℂ)) =
      ((1 : Matrix (Fin C₀.split.blockCount) (Fin C₀.split.blockCount) ℂ) ⊗ₖ Ub.passage) *
        successiveCablePassage (restrictProbePassage (C₀.carriedAtomProbeChart x.selected.representative B.root)
          (mixedProbePassage Ua.passage Ub.passage)) (ownPass D B x) := by
  have : Nonempty (Fin C₀.split.blockCount) := ⟨B.root⟩
  obtain ⟨chartRight, -, range, -⟩ := ownPass_laws D B x
  exact current_codeCube_two Ua.passage Ub.passage
    (passageBlock_rowResolution Ua.passage Ua.coiso Ua.hermitian_block)
    (passageBlock_rowResolution Ub.passage Ub.coiso Ub.hermitian_block) diag_a diagB _
    (C₀.carriedAtomProbeChart x.selected.representative B.root) (ownPass D B x) _
    (restrictProbePassage_block_slide _ (C₀.carriedAtomProbeChart_isometry x.selected.representative
      x.selected.iso x.selected.coiso B.root) _ (B.label_mixedSourceProbe_keeps x Ua Ub))
    chartRight (checkerboardCurrentOppositePassage_chart _ _ chartRight range)

end SymPlGH.Even.Support
