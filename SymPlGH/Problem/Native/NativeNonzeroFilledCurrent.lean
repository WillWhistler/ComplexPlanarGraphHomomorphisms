module

public import SymPlGH.Problem.Native.NativeFilledReaderCurrent
public import SymPlGH.Problem.Native.NativeFilledReaderChannel

/-!
# A nonzero filled state supplies its normalized occupied current
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour

/-- The actual Gram of a nonzero state chooses a normalized
verification state on the same original cut. This choice does
not change the placed channel or its actual reflected mate. -/
theorem exists_nonzeroFilledReaderCurrent
    {pass : Matrix (X × I) (I × X) ℂ} (blocks : CheckerboardBlockProjections pass)
    (ψ : X → ℂ) (live : ψ ≠ 0)
    (native : let T := (star ψ ⬝ᵥ ψ)⁻¹ • adjacentChoiOperator ((filledReaderFactor pass ψ) * (filledReaderFactor pass ψ)ᴴ)
      NativeAnchoredChannel R host pins embed T ∧ NativeAnchoredChannel R host pins embed Tᴴ) :
    ∃ c : ℂˣ,
      let φ := (c : ℂ) • ψ
      let U := normalizedGramChannel (filledReaderFactor pass φ) 1
      star φ ⬝ᵥ φ = 1 ∧
      NativeAnchoredChannel R host pins embed U ∧ NativeAnchoredChannel R host pins embed Uᴴ ∧
      Nonempty (D.FilledReaderCurrent pass φ) := by
  obtain ⟨c,norm,normalization⟩ := exists_filledReaderGramNormalization (pass := pass) ψ live
  have cLive : c ≠ 0 := by
    intro zero
    simp [zero] at norm
  let s := Units.mk0 c cLive
  let φ := c • ψ
  let U := normalizedGramChannel (filledReaderFactor pass φ) 1
  change _ = U at normalization
  have source : NativeAnchoredChannel R host pins embed U ∧ NativeAnchoredChannel R host pins embed Uᴴ := by
    have read := native
    dsimp only at read
    rw [normalization] at read
    exact read
  exact ⟨s,norm,source.1,source.2,D.exists_filledReaderCurrent blocks φ norm source.1 source.2⟩

end SymPlGH.TwoSorted.NativeBankShoreData
