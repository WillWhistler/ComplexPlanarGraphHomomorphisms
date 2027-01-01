module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsPlaces
public import SymPlGH.Evaluation.Odd.Codes.OpenedReaders4Traces
public import SymPlGH.Evaluation.Odd.Codes.JointBlockLabels
public import SymPlGH.Evaluation.Odd.Record.CopiedPointCentral
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLitClosure
public import SymPlGH.Evaluation.Odd.Record.FrameCentralBlocks
public import SymPlGH.Evaluation.Odd.Record.FramePieceCountsOrth
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport
public import SymPlGH.Evaluation.Odd.Selection.SuperLoopsExist
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.PositionMapCentral
public import SymPlGH.Evaluation.Odd.Record.CodeVectorImages
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyOrth
public import SymPlGH.Evaluation.Odd.Record.BendWirePairCut
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersJointTraces

/-!
# A place cut of the centre is a position cut at each block (Lemmas 15.17 and 13.19)

Lemma 15.17,
Lemma 13.19 (the images of the points at a slot).

Write the basis vectors of the code of a sort through its points, `e_h = Σ_t K_(h t) v_t`, with the points summing to
the unit (`Σ_t v_t = η`). The place cut at `x` is then `D_x = Σ_t R(γ_x(v_t)) ⊗ Ĉ_t` with
`Ĉ_t = Σ_h K_(h t) ρ_hᴴ` (`placeCut_eq_pointSum`), and the images `R(γ_x(v_t))` sum to `1`. When they are `0/1` block
sums (`slotImg_blockMask` for points crossing every code literally), at each block unit exactly one point lives:
`(E_α ⊗ 1) D_x = (E_α ⊗ 1)(1 ⊗ Ĉ_(t₀))` (`placeCut_leftBlock`). This is the input I1 of
`HeadCuts.headPieces_countsAt_of_positions` on the left, with the position cuts `1 ⊗ Ĉ_t`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd)

namespace ResolvedChargedData

variable {W : Type} [Fintype W] [DecidableEq W] {s : Bool ⊕ (openedNewCodes Dt L).τ}
  (ρ : Matrix W (((openedNewCodes Dt L).family.code s).H × W) ℂ) (x : Fin (X.base.slots s))
  {Pt : Type} [Fintype Pt] [DecidableEq Pt] (v : Pt → ((openedNewCodes Dt L).family.code s).H → ℂ)
  (K : ((openedNewCodes Dt L).family.code s).H → Pt → ℂ)

/-- The image of the point `t` at the place `x`, as a right multiplication of the frame. -/
abbrev pointRMul (t : Pt) : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ :=
  rightMulM X.mB (∑ h, v t h • R'.copyImage s x h)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
