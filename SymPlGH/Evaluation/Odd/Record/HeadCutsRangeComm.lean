module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreRangeComm
public import SymPlGH.Evaluation.Odd.Record.HeadCutsRefineLeg
public import SymPlGH.Evaluation.Odd.Record.HeadPieceRightMet

/-!
# The place cuts of the centre commute with the old pieces, from a selector (Lemma 15.17)

Lemmas 13.19 and 15.17.

For head cuts `E_c` of the fused letters and the opened readers `Θ_i`, the old pieces `E_c Θ_i` are orthogonal
projections, left linear and passing the right action of the reference through the inverse passage of the pair word.
A place cut `D^Z_x` of an action of the code of the centre passes the same right action. When `D^Z_x` acts on each old
piece through a frame operator `S` commuting with the partial trace of the piece (the selector of the controlled first
marginal, `C E_c Θ_i = (S ⊗ 1) E_c Θ_i`), the place cut commutes with the piece
(`HeadCuts.placeComm_range_of_selector`, by `CentreRange.comm_of_selector`): the input `hcomm` of
`HeadCuts.refinePlace`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd}

namespace ResolvedChargedData

variable (X) {W : Type} [Fintype W] [DecidableEq W]

set_option hygiene false in
local notation "DP" s:max ρ:max i:max => X.placeCut (W := W) s ρ i

set_option hygiene false in
local notation "K" s:max => (openedNewCodes Dt L).family.code s

/-- **The place cut of the centre commutes with an old three-place piece, from its controlled first marginal**
(Lemma 15.17): for place actions `ρ_L, ρ_R, ρ_J, ρ_Z` on a word `W`, the
three place cuts `D^L, D^R, D^J` commuting with each other, all four passing the right action of the reference through
the inverse `cᴴ` of a unitary passage with unitary frame swap, and the slices of `ρ_Z` the combinations
`r_z = Σ_t F(t, z) p_(t_J) (q^L_(t_L) q^R_(t_R))` of products of the slices of the other three (`hr`, the controlled
first marginal (1A)), the place cut `D^Z_x` commutes with the piece `D^L D^R D^J`. -/
theorem placeCut_comm_piece_of_marginal (sL sR sJ sZ : Bool ⊕ (openedNewCodes Dt L).τ)
    (ρL : Matrix W ((K sL).H × W) ℂ) (ρR : Matrix W ((K sR).H × W) ℂ) (ρJ : Matrix W ((K sJ).H × W) ℂ)
    (ρZ : Matrix W ((K sZ).H × W) ℂ) (hρL : (K sL).PlaceAction ρL) (hρR : (K sR).PlaceAction ρR)
    (hρJ : (K sJ).PlaceAction ρJ) (hρZ : (K sZ).PlaceAction ρZ)
    (iL : Fin (X.base.slots sL)) (iR : Fin (X.base.slots sR)) (iJ : Fin (X.base.slots sJ))
    (x : Fin (X.base.slots sZ))
    (hLR : DP sL ρL iL * DP sR ρR iR = DP sR ρR iR * DP sL ρL iL)
    (hLJ : DP sL ρL iL * DP sJ ρJ iJ = DP sJ ρJ iJ * DP sL ρL iL)
    (hRJ : DP sR ρR iR * DP sJ ρJ iJ = DP sJ ρJ iJ * DP sR ρR iR)
    (c : Matrix (W × Fin X.base.rdim) (Fin X.base.rdim × W) ℂ) (hu : cᴴ * c = 1)
    (hsw : frameSwap c * (frameSwap c)ᴴ = 1)
    (hrL : DP sL ρL iL * rightActThrough X.mB cᴴ =
      rightActThrough X.mB cᴴ * (DP sL ρL iL ⊗ₖ (1 : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)))
    (hrR : DP sR ρR iR * rightActThrough X.mB cᴴ =
      rightActThrough X.mB cᴴ * (DP sR ρR iR ⊗ₖ (1 : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)))
    (hrJ : DP sJ ρJ iJ * rightActThrough X.mB cᴴ =
      rightActThrough X.mB cᴴ * (DP sJ ρJ iJ ⊗ₖ (1 : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)))
    (hr_z : DP sZ ρZ x * rightActThrough X.mB cᴴ =
      rightActThrough X.mB cᴴ * (DP sZ ρZ x ⊗ₖ (1 : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)))
    (F : (K sJ).H × ((K sL).H × (K sR).H) → (K sZ).H → ℂ)
    (hr : ∀ z, placeSlice ρZ z = ∑ t, F t z • (placeSlice ρJ t.1 * (placeSlice ρL t.2.1 * placeSlice ρR t.2.2))) :
    DP sZ ρZ x * (DP sL ρL iL * DP sR ρR iR * DP sJ ρJ iJ) =
      (DP sL ρL iL * DP sR ρR iR * DP sJ ρJ iJ) * DP sZ ρZ x := by
  set A := DP sL ρL iL with hA
  set B := DP sR ρR iR with hB
  set Cj := DP sJ ρJ iJ with hCj
  have hAA : A * A = A := (X.placeCut_orth hρL iL iL).trans (ite_eq_left rfl)
  have hBB : B * B = B := (X.placeCut_orth hρR iR iR).trans (ite_eq_left rfl)
  have hCC : Cj * Cj = Cj := (X.placeCut_orth hρJ iJ iJ).trans (ite_eq_left rfl)
  have hP := CentreRange.prod3_herm_idem A B Cj (X.placeCut_herm hρL iL) (X.placeCut_herm hρR iR)
    (X.placeCut_herm hρJ iJ) hAA hBB hCC hLR hLJ hRJ
  have hJ : Cj * (A * B * Cj) = A * B * Cj := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hLJ, Matrix.mul_assoc A Cj B, ← hRJ, ← Matrix.mul_assoc,
      Matrix.mul_assoc, hCC]
  have hL' : A * (A * B * Cj) = A * B * Cj := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAA]
  have hR' : B * (A * B * Cj) = A * B * Cj := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hLR, Matrix.mul_assoc A B B, hBB]
  have hsel := CentreRange.selector_of_marginal (K sJ) (K sL) (K sR) ρJ ρL ρR
    (fun h => rightMulM X.mB (R'.copyImage sJ iJ h)) (fun h => rightMulM X.mB (R'.copyImage sL iL h))
    (fun h => rightMulM X.mB (R'.copyImage sR iR h)) hρJ hρL hρR
    (CentreSelector.slot_anti R' iJ) (CentreSelector.slot_anti R' iL) (CentreSelector.slot_anti R' iR)
    (A * B * Cj) hJ hL' hR' (fun z => rightMulM X.mB (R'.copyImage sZ x z)) (placeSlice ρZ) F hr
  have hDr : A * B * Cj * rightActThrough X.mB cᴴ =
      rightActThrough X.mB cᴴ * ((A * B * Cj) ⊗ₖ (1 : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)) :=
    mul_rightAct_of_rightAct _ _ _ (mul_rightAct_of_rightAct _ _ _ hrL hrR) hrJ
  have hPR := CentreRange.ptrOpen_comm_rightMulM_of_right X.mB c hu hsw (A * B * Cj) hDr
  have hc : ∀ w, Commute (ptrOpen (A * B * Cj)) (rightMulM X.mB w) := fun w => hPR w
  have hPS := (Commute.sum_right _ _ _ fun z _ => Commute.sum_right _ _ _ fun t _ =>
    ((hc (R'.copyImage sZ x z)).mul_right
      ((CentreRange.commute_pointOp _ (K sJ) _ (fun h => hc (R'.copyImage sJ iJ h)) t.1).mul_right
        ((CentreRange.commute_pointOp _ (K sL) _ (fun h => hc (R'.copyImage sL iL h)) t.2.1).mul_right
          (CentreRange.commute_pointOp _ (K sR) _ (fun h => hc (R'.copyImage sR iR h)) t.2.2)))).smul_right
      (star (F t z)) :
    Commute (ptrOpen (A * B * Cj)) (∑ z, ∑ t, star (F t z) • (rightMulM X.mB (R'.copyImage sZ x z) *
        (CentreRange.pointOp (K sJ) (fun h => rightMulM X.mB (R'.copyImage sJ iJ h)) t.1 *
          (CentreRange.pointOp (K sL) (fun h => rightMulM X.mB (R'.copyImage sL iL h)) t.2.1 *
            CentreRange.pointOp (K sR) (fun h => rightMulM X.mB (R'.copyImage sR iR h)) t.2.2)))))
  have hDl : ∀ w, (leftMulM X.mB w ⊗ₖ (1 : Matrix W W ℂ)) * (A * B * Cj) =
      (A * B * Cj) * (leftMulM X.mB w ⊗ₖ (1 : Matrix W W ℂ)) := fun w =>
    mul_comm_of_comm _ _ _ (mul_comm_of_comm _ _ _ (X.placeCut_left iL w) (X.placeCut_left iR w))
      (X.placeCut_left iJ w)
  have h := CentreRange.comm_of_selector X.mB X.mB_assoc R'.toSlotFrame.unit
    (CentreRange.rightMulM_mulVec_leftUnit _ _ R'.toSlotFrame.unit_mul)
    (CentreRange.leftMulM_mulVec_rightUnit _ _ R'.toSlotFrame.mul_unit) c hu hsw (DP sZ ρZ x) (A * B * Cj)
    (X.placeCut_herm hρZ x) hP.1 hP.2 hDl hDr hr_z _ hPS.eq hsel
  exact h

end ResolvedChargedData

namespace ResolvedChargedData.ExtendedReaders.HeadCuts

variable {E : X.ExtendedReaders}

end ResolvedChargedData.ExtendedReaders.HeadCuts

end SymPlGH.Evaluation.Odd.Record
