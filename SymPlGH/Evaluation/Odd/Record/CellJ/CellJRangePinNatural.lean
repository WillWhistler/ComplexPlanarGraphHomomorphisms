module

public import SymPlGH.Evaluation.Odd.Codes.PinSplitImageLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Codes.PinKernelComm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleRight
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The readings at the pins of an actual map of words of the cell commute with the pin kernels (Lemma 15.17)

Lemma 15.17 (the reading of an actual map is linear over the one-slot algebra: it commutes with
the left multiplications and with the right actions through the passage), Lemma 15.17.

A pin-diagonal matrix commuting with the right actions through a passage commutes with the pin kernels
(`pinBlock_pinKernel_comm`): `R_p K_(p p' x) = K_(p p' x) R_(p')`. At `p = p'` the reading at `p` commutes with every
block `u_(x p)`, so the part of a fixed vector moved to `x` stays fixed by the reading at `p` (`pinSplit_fixed` with
the constant family).

At the cell the reading of an actual map of words (`pairReadAll`) has both properties (`pairReadAll_pinDiag`,
`pairReadAll_right`). So the reading `rhat g` at the pins commutes with the pin kernels of `cellPassKept`
(`rhat_pinKernel_comm`). For the range `J′` of the comparison code this is the law for `jLamG`
(`jLamG_pinKernel_comm`), and its parts are fixed by `jLamG p` (`jLamG_pinSplit_fixed`).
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

/-- **The reading of an actual map at every point pair commutes with the pin kernels of the passage**:
`R_p K_(p p' x) = K_(p p' x) R_(p')` for `R = pairReadAll g`. -/
theorem pairReadAll_pinKernel_comm {U : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ U}
    (hg : g.hom ∈ (EActY).actual) (p p' x : oneSlotPt S)
    (a s : Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))) ((CBaseY) U)) :
    ∑ b, pairReadAll Y g (p, a) (p, b) * pinKernel (cellPairPassMat Y U) p p' x b s =
      ∑ b, pinKernel (cellPairPassMat Y U) p p' x a b * pairReadAll Y g (p', b) (p', s) := by
  refine pinBlock_pinKernel_comm (cellPairPassMat Y U) (fun p₁ q₁ h a₁ b₁ => ?_) (fun z => ?_) p p' x a s
  · exact pairReadAll_pinDiag Y hg h a₁ b₁
  · have r := pairReadAll_right Y hg z
    unfold passRightAct at r
    rw [rightMulR_copyReg] at r
    exact r

end RNatCell

end SymPlGH.Evaluation.Odd.Record
