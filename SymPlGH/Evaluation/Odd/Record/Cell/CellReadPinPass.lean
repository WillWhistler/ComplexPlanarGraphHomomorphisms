module

public import SymPlGH.Evaluation.Odd.Codes.PinSplitImageLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleRight
public import SymPlGH.Evaluation.Odd.Codes.PinConst
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of an actual map at a pin commutes with the blocks of the passage of the pins at that pin (Lemma 15.17)

Lemma 15.17 (the reading of an actual map is linear over the one-slot algebra: it commutes with the
left multiplications and with the right actions through the passages; the passage of the pins through a word is a
magic matrix of projections), Lemma 15.17.

At the cell the reading of an actual map `g : U → W` at every pin (`pairReadAll`) is diagonal in the pins and commutes
with the right actions through the passages of the pins through the base words of `U` and `W`; these passages are magic.
So its block `g_p` at the pin `p` satisfies `Bᵂ_(x p) g_p = g_p Bᵁ_(x p)` (`pairReadAll_samePin`), and when the
blocks of `g` do not depend on the pin the pins pass `g`: `Bᵂ_(x s) g_s = g_x Bᵁ_(x s)` (`pairReadAll_pinPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.CBaseY Notation.EActY

/-- **The block of the reading of a map at a pin.** -/
abbrev pinBlockRead {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (p : oneSlotPt S) :
    Matrix (wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))) ((CBaseY) W))
      (wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))) ((CBaseY) U)) ℂ :=
  Matrix.of fun a b => pairReadAll Y g (p, a) (p, b)

/-- **The passage of the pins through the base word of a word of the cell is magic.** -/
theorem cellPairPassMat_magic' (U : Detectors.Alpha.AWords (LObjY)) :
    CheckerboardBlockProjections (cellPairPassMat Y U) := by
  rw [cellPairPassMat_eq_pairPassage]
  exact pairPassage_magic _

/-- **The reading of an actual map at a pin commutes with the blocks of the passage of the pins at that pin**:
`Bᵂ_(x p) g_p = g_p Bᵁ_(x p)`. -/
theorem pairReadAll_samePin {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (x p : oneSlotPt S) :
    passageBlock (cellPairPassMat Y W) x p * pinBlockRead Y g p =
      pinBlockRead Y g p * passageBlock (cellPairPassMat Y U) x p :=
  samePin_comm_of_magic (cellPairPassMat Y U) (cellPairPassMat Y W) (cellPairPassMat_magic' Y U)
    (cellPairPassMat_magic' Y W) (fun _ _ h a b => pairReadAll_pinDiag Y hg h a b) (fun z => by
      have r := pairReadAll_right Y hg z
      unfold passRightAct at r
      rw [rightMulR_copyReg] at r
      exact r) x p

end RNatCell

end SymPlGH.Evaluation.Odd.Record
