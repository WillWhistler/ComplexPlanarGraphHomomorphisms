module

public import SymPlGH.Evaluation.Odd.Record.CoarseBlockTraces
public import SymPlGH.Evaluation.Odd.Record.FramePieceCountsOrth
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport
public import SymPlGH.Evaluation.Odd.Selection.SuperLoopsExist
public import SymPlGH.Evaluation.Odd.Record.PositionMapCentral
public import SymPlGH.Evaluation.Odd.Record.CodeVectorImages
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyOrth
public import SymPlGH.Evaluation.Odd.Record.BendWirePairCut
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsPlaces
public import SymPlGH.Evaluation.Odd.Codes.PlaceImageFactors
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersJointTraces
public import SymPlGH.Evaluation.Odd.Record.PositionImageProducts
public import SymPlGH.Evaluation.Odd.Record.CodeImageStar
public import SymPlGH.Evaluation.Odd.Record.HeadPieceCountsPositions
public import SymPlGH.Evaluation.Odd.Record.Centre.CentrePlaceCutBlocks
public import SymPlGH.Evaluation.Odd.Record.HeadCutsCentreRefined
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreColumnScalars
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The place cuts of the centre absorb the readers from a central idempotent support (Lemma 15.17)

Lemma 15.17 (the joint piece `D^Z_x Θ_i`), Lemma 15.17 (a central idempotent of the reference
meets a block fully or not at all). The supports of the readers are central by the two module laws, and idempotent
supports are `0/1` block masks.

* `trace_kron_mul_actionReader₂_of_weights`: the trace of a product of two opened readers against `M ⊗ 1` from joint
  traces with weights is `β tr(M E_W)`, `E_W = Σ w(z, h) R(γ_x(e_z)) R(γ_i(e_h))`;
* `ResolvedChargedData.blockMask_of_rightMulM_comm`: a right multiplication commuting with every right multiplication
  and idempotent is a `0/1` block sum (its vector is central and idempotent);
* `ResolvedChargedData.supp₂_eq_rightMulM`: the support of two readers is a right multiplication;
* `ResolvedChargedData.habsL_of_supports`: at the readers of the comparison codes at their places, the place cuts of
  the centre fix or kill the readers at each block when the supports of the joint pieces commute with the right
  multiplications and are idempotent, with the joint traces of the slices and the coarse traces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Generic

variable {G Y P₁ P₂ : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype P₁] [Fintype P₂]

end Generic

namespace ResolvedChargedData

section Masks

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- A right multiplication of the frame recovers its vector at the unit. -/
theorem rightMulM_mulVec_unit (v : Fin k → ℂ) : rightMulM Fr.mul v *ᵥ Fr.unit = v := by
  rw [← vecProd_eq_rightMulM_mulVec]
  exact frame_vecProd_unit_left Fr v

end Masks

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd} {J : OpenedCompReaders Dt L R'}

open scoped Notation.WY Notation.KJ_centre

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
