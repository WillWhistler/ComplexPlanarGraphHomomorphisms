module

public import SymPlGH.Problem.Native.NativeFilledReaderBankChart
public import SymPlGH.Problem.Native.NativeTransparentCompletionOpposite
public import SymPlGH.Problem.Native.NativeBankProductPassages

/-!
# Both passage equations in the selected inverse chart
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData.FilledReaderCurrent

open SymPlGH CopyPartition
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  {side oppositeSide : Bool} {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} {D : NativeBankShoreData C}
  {pass : Matrix (X × I) (I × X) ℂ} {ψ : X → ℂ} (F : D.FilledReaderCurrent pass ψ)

local notation "Atom" => Fin C.split.blockCount
local notation "Id" => (1 : Matrix I I ℂ)
local notation "Source" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed
local notation "scale" => (Real.sqrt (Fintype.card I : ℝ) : ℂ)

/-- The selected inverse vacuum reconstructs the very same
filled state in the original old carrier chart. -/
theorem selected_completion_vacuum (blocks : CheckerboardBlockProjections pass)
    (U : Matrix Atom Atom ℂ) (root : Uᴴ.col D.root = Pi.single D.root 1) :
    (F.completionTable * Uᴴ) *ᵥ Pi.single D.root 1 = ψ := by
  rw [← Matrix.mulVec_mulVec,Matrix.mulVec_single_one,root,Matrix.mulVec_single_one,
    F.completionTable_root blocks]

/-- The same-shore passage is natural in the canonical bank
coordinates of the selected genuine inverse. -/
theorem selected_completion_own (blocks : CheckerboardBlockProjections pass)
    (fine : NativeSplitCodeClasses F.individual (F.commonOwner D.root))
    {probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed} {source : Source}
    (T : D.InverseBankVacuum probe (ActualCurrentBank.label F.placed) source)
    (U : Matrix Atom Atom ℂ)
    (chart : C.carriedAtomProbeChart T.inverse.selected.representative D.root * U = F.completionInverseChart)
    (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) :
    pass * (Id ⊗ₖ (F.completionTable * Uᴴ)) =
      ((F.completionTable * Uᴴ) ⊗ₖ Id) * checkerboardCurrentOppositePassage scale
        (C.carriedAtomProbeChart T.inverse.selected.representative D.root) := by
  let K := C.carriedAtomProbeChart T.inverse.selected.representative D.root
  have back : F.completionInverseChart * Uᴴ = K := by
    rw [← chart,Matrix.mul_assoc,coiso,Matrix.mul_one]
  have chartPassage := currentOwnPassage_chartChange scale K F.completionInverseChart Uᴴ back (by
    rw [Matrix.conjTranspose_conjTranspose,iso])
  exact compose_carrier_maps (checkerboardCurrentOppositePassage scale K) F.completionOwnPassage pass
    Uᴴ F.completionTable chartPassage (F.completionOwnPassage_natural blocks fine)

omit [Nonempty I] in
/-- When the filled state was transparent on the opposite shore,
the selected inverse's original equal-source cable gives the other
naturality equation as well. -/
theorem selected_completion_opposite
    (opposite : Matrix (X × I) (I × X) ℂ) (s : Matrix (I × I) (I × I) ℂ)
    (cube : MatrixPassNatural (successiveCablePassage pass opposite) (successiveCablePassage opposite pass) s)
    (transparent : ∀ y x, passageBlock opposite y x *ᵥ ψ = if y = x then ψ else 0)
    (inverse : s * sᴴ = 1) (hermitian : ∀ y x, (passageBlock sᴴ y x).IsHermitian)
    {probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed} {source : Source}
    (T : D.InverseBankVacuum probe (ActualCurrentBank.label F.placed) source)
    (U : Matrix Atom Atom ℂ)
    (chart : C.carriedAtomProbeChart T.inverse.selected.representative D.root * U = F.completionInverseChart)
    (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) :
    opposite * (Id ⊗ₖ (F.completionTable * Uᴴ)) =
      ((F.completionTable * Uᴴ) ⊗ₖ Id) *
        restrictProbePassage (C.carriedAtomProbeChart T.inverse.selected.representative D.root)
          (mixedProbePassage sᴴ sᴴ) := by
  let K := C.carriedAtomProbeChart T.inverse.selected.representative D.root
  have back : F.completionInverseChart * Uᴴ = K := by
    rw [← chart,Matrix.mul_assoc,coiso,Matrix.mul_one]
  have chartPassage := currentOppositePassage_chartChange (mixedProbePassage sᴴ sᴴ)
    K F.completionInverseChart Uᴴ back (by rw [Matrix.conjTranspose_conjTranspose,iso])
  exact compose_carrier_maps (restrictProbePassage K (mixedProbePassage sᴴ sᴴ))
    (restrictProbePassage F.completionInverseChart (mixedProbePassage sᴴ sᴴ)) opposite
    Uᴴ F.completionTable chartPassage
    (F.completionOppositePassage_natural opposite s cube transparent inverse hermitian)

end SymPlGH.TwoSorted.NativeBankShoreData.FilledReaderCurrent
