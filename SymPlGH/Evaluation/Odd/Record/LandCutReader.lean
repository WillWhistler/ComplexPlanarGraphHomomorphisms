module

public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedCutFix

/-!
# Pin data of a reader carried to its cut reader (Lemma 15.17)

See Lemma 15.17.

For a cut `L` commuting with the twisted pins and the twisted right multiplications, the pin data of a reader `Θ`
carry over to the cut reader `(L ⊗ 1) Θ`: an agreement of slices on the part under a pin (`pinAgree_cut`) and the
fixing by the pinned place cut on the first letter (`pinnedPlaceCut_fix_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section CutReader

variable {r Y₁ Y₂ H : Type} [Fintype r] [DecidableEq r] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
  [DecidableEq Y₂] [Fintype H]

/-- **The pinned place cut on the first letter fixes the cut reader when it fixes the reader** and the cut commutes
with the twisted right multiplications. -/
theorem pinnedPlaceCut_fix_cut (α β : Matrix r r ℂ) (w : H × H → ℂ) (Rr : H → Matrix r r ℂ)
    (σ : H → Matrix Y₁ Y₁ ℂ) (L : Matrix r r ℂ) (hLR : ∀ h, (α * Rr h * β) * L = L * (α * Rr h * β))
    (Θ : Matrix (r × (Y₁ × Y₂)) (r × (Y₁ × Y₂)) ℂ) (hD : pinnedPlaceCut (Y₂ := Y₂) α β w Rr σ * Θ = Θ) :
    pinnedPlaceCut (Y₂ := Y₂) α β w Rr σ * ((L ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * Θ) =
      (L ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * Θ :=
  pinnedPlaceCutJ_fix_cut α β w Rr (fun h => σ h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) L hLR Θ hD

end CutReader

end SymPlGH.Evaluation.Odd.Record
