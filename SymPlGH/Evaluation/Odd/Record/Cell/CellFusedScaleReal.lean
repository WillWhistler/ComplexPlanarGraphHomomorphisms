module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFusedScale

/-!
# The scale of the fused pair actions at the cell is real (Section 15)

See Section 15.

The scale `ξ = q hostScaleA` of the one-sided contractions is `q` times the product of the inverse square roots of the
scales of the two vacua, a real number; so its value is its own conjugate (`RNatCell.star_fusedScale`,
`RNatCell.exists_fusedScale_real`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The scale of the product of the host is real.** -/
theorem star_hostScaleA : star (hostScaleA Y) = hostScaleA Y := by
  unfold hostScaleA RangeClosure.k
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]

end SymPlGH.Evaluation.Odd.Record.RNatCell
