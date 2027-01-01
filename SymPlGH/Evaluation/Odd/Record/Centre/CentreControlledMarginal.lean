module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadPinScalar

/-!
# The controlled first marginal of the centre action at the cell (Lemma 15.17)

Lemma 15.17 (the first position map kept by the comparison code; the projections of the
distinct points sum to I on Y_(ij); the raw matrix of a junction
`ρ_J(x) B^R(p_R) B^L(p_L)`), Section 15 (the transported index).

The statement (1A) of the selector route: the slices of the host action of the centre on the pair word of a fused
letter are combinations of the products of the slices of the action of the comparison code with the junction blocks
of the two old codes at the copied row (`headPinBlock`), in the order of (A):
`r_z = Σ_(a, p) F((a, p), z) p_a (Q_p ⊗ 1)` (`CentreControlledMarginal`). With the reader laws of the comparison code
and of the old codes, this gives the selector identity `D^Z D_3 = (G ⊗ 1) D_3`
(`CentreSelector.pull_sub`, `pull_prod`, `joint_selector`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)

/-- **The controlled first marginal** (1A) of the action `A` of the coordinates of the opened word of the centre on the
head letters, against the action `Act` of the points of the comparison code and the junction blocks of the two old
codes at the copied row Lemma 15.17: at the shore `j`, a coefficient array `F` with
`r_z = Σ_(a, p) F((a, p), z) p_a (Q_p ⊗ 1)`. -/
def CentreControlledMarginal
    (A : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (j : Fin 2) : Prop :=
  ∃ F : (Dt (RNatSort.comp j)).code.H × oneSlotPt S → ((openedNewCodes Dt L).family.code
      (Sum.inr RNatSort.centre)).H → ℂ,
    ∀ z, placeSlice (ResolvedChargedData.centreHostAction Dt L A j) z =
      ∑ x : (Dt (RNatSort.comp j)).code.H × oneSlotPt S, F x z •
        (placeSlice (openedPointAction Dt L Act j) x.1 *
          (headPinBlock Y j x.2 ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
