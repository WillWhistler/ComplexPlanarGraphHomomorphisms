module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidActProduct
public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reader in the middle of the pair commutes with the pin blocks of `W` into the copied pin (Lemma 15.17)

See Lemma 15.17.

At the cell of a support pair (`RNatCell`), for a right action `r : Wᵛ X₁ → Wᵛ` and a left action `l : X₂ W → W` whose
realization is fixed by the position of the cell, the action in the middle `midTensor r l` reads at the pin `s` and
the coordinate `h` of `X₁ X₂` as `R_(s, a) ⊗ L_b` on the coordinates of `Wᵛ W` (`RNatCell.cellMidSlice_kron`), the
right leg cut to the copied point pair `t₀` past `Wᵛ` and the left leg at `t₀`. A weight `wt` on the coordinates of
`X₁ X₂` gives the reader in the middle summed over the pins, `J = Σ_h wt(h) Σ_s R_(s, a) ⊗ L_b` (`RNatCell.cellMidJ`,
`RNatCell.cellMidJ_eq_slices`).

The second letter enters `J` only through the left leg. When the left leg lives in the corner of the block
`B^W(t₀, t₀)` of the passage of the pins through `W`, `B^W(t₀, t₀) L_b B^W(t₀, t₀) = L_b`, it commutes with every block
`B^W(p, t₀)` into the copied pin, since these are orthogonal projections (`Fine.corner_comm_passageBlock`), and so
`J` commutes with `1 ⊗ B^W(p, t₀)` (`RNatCell.cellMidJ_comm_pinW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY Notation.AlphY Notation.PosEY

/-- **The right leg at a pin**, on the coordinates of `Wᵛ`: the right action cut to the copied point pair past `Wᵛ`. -/
def cellRightLegAt {X₁ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y)
    (ta : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) X₁)) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (cellWv Y))) (Fine.wordTy (YB) ((CBaseY) (cellWv Y))) ℂ :=
  (cellPtRead Y).cutRAct r (cellPairPt S) ta

/-- **The left leg at the copied point pair**, on the coordinates of `W`. -/
def cellLeftLegAt {X₂ : Detectors.Alpha.AWords (LObjY)} (l : X₂ ⊗ cellW Y ⟶ cellW Y)
    (b : Fine.wordTy (YB) ((CBaseY) X₂)) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (cellW Y))) (Fine.wordTy (YB) ((CBaseY) (cellW Y))) ℂ :=
  (cellPtRead Y).cutLAct l (cellPairPt S) b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
