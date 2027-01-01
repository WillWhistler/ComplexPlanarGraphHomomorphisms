module

public import SymPlGH.Evaluation.Odd.Record.OldHostPairMoves
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCodePassHostG2
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host moves of the two old images are the adjoint blocks of the cell pin passage (Lemmas 15.17 and 13.19)

Lemmas 13.19 and 15.17.

The pin passage of the cell through the base word of a word `U` is the cable of the passages of the two old codes
(`pairPassage`), so its block at the pins `(x, y)`, `(x', y')` is the product of the blocks of the two old codes through
the letters of charge `±1` of `U` (`RNatCell.cellPairPassMat_block`). When those letters are the host word of four wire
pairs, the moves of the images of the points of the two old codes through the host are the adjoint blocks of these
passages (`ResolvedChargedData.hostPairMoves_inl`), and the two blocks commute (the literal crossing of the two old
codes), so the product of the host moves of the two images is the adjoint block of the cell pin passage
(`RNatCell.hostPairMoves_inl_mul_cellPairPassMat`): `M_L(x', x) M_R(y', y) = (B^U_((x, y) (x', y')))ᴴ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.PBY Notation.AlphY

/-- **The block of the cell pin passage at two pairs of pins is the product of the blocks of the two old codes**
through the letters of charge `±1` of the word, on their coordinates (`cellKeptEquiv`). -/
theorem cellPairPassMat_block (U : Detectors.Alpha.AWords (LObjY)) (x x' : S.outer.X false)
    (y y' : S.outer.X true) :
    (passageBlock (cellPairPassMat Y U) (x, y) (x', y')).submatrix (cellKeptEquiv Y U) (cellKeptEquiv Y U) =
      passageBlock ((oldWordCarrier S (wireKept period ((AlphY).rword U))).pass false) x x' *
        passageBlock ((oldWordCarrier S (wireKept period ((AlphY).rword U))).pass true) y y' := by
  have h0 : (passageBlock (cellPairPassMat Y U) (x, y) (x', y')).submatrix (cellKeptEquiv Y U) (cellKeptEquiv Y U) =
      (passageBlock (pairPassage (wordCar (PBY) (wireBase Y ((AlphY).rword U)))) (x, y) (x', y')).submatrix
        (wireCoordEquiv Y ((AlphY).rword U)) (wireCoordEquiv Y ((AlphY).rword U)) :=
    congrArg (fun M => (passageBlock M (x, y) (x', y')).submatrix (cellKeptEquiv Y U) (cellKeptEquiv Y U))
      (cellPairPassMat_eq_pairPassage Y U)
  have hm : (passageBlock (pairPassage (wordCar (PBY) (wireBase Y ((AlphY).rword U)))) (x, y) (x', y')).submatrix
        (wireCoordEquiv Y ((AlphY).rword U)) (wireCoordEquiv Y ((AlphY).rword U)) =
      passageBlock (((wordCar (PBY) (wireBase Y ((AlphY).rword U))).pass false).submatrix
        (Prod.map (wireCoordEquiv Y ((AlphY).rword U)) id) (Prod.map id (wireCoordEquiv Y ((AlphY).rword U)))) x x' *
      passageBlock (((wordCar (PBY) (wireBase Y ((AlphY).rword U))).pass true).submatrix
        (Prod.map (wireCoordEquiv Y ((AlphY).rword U)) id) (Prod.map id (wireCoordEquiv Y ((AlphY).rword U)))) y y' :=
    (Matrix.submatrix_mul_equiv (passageBlock ((wordCar (PBY) (wireBase Y ((AlphY).rword U))).pass false) x x')
      (passageBlock ((wordCar (PBY) (wireBase Y ((AlphY).rword U))).pass true) y y')
      (wireCoordEquiv Y ((AlphY).rword U)) (wireCoordEquiv Y ((AlphY).rword U))
      (wireCoordEquiv Y ((AlphY).rword U))).symm
  have hf : passageBlock (((wordCar (PBY) (wireBase Y ((AlphY).rword U))).pass false).submatrix
      (Prod.map (wireCoordEquiv Y ((AlphY).rword U)) id) (Prod.map id (wireCoordEquiv Y ((AlphY).rword U)))) x x' =
      passageBlock ((oldWordCarrier S (wireKept period ((AlphY).rword U))).pass false) x x' :=
    congrArg (fun A => passageBlock A x x') (wordCar_pass_wireBase Y false ((AlphY).rword U))
  have ht : passageBlock (((wordCar (PBY) (wireBase Y ((AlphY).rword U))).pass true).submatrix
      (Prod.map (wireCoordEquiv Y ((AlphY).rword U)) id) (Prod.map id (wireCoordEquiv Y ((AlphY).rword U)))) y y' =
      passageBlock ((oldWordCarrier S (wireKept period ((AlphY).rword U))).pass true) y y' :=
    congrArg (fun A => passageBlock A y y') (wordCar_pass_wireBase Y true ((AlphY).rword U))
  exact h0.trans (hm.trans (congrArg₂ HMul.hMul hf ht))

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R : Cd.FrameResolution k)
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame
    (R.carrierLetters (frobChargedCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W')) letterSort lrd)
  (E : X.ExtendedReaders)

/-- **The product of the host moves of the images of the points of the two old codes is the adjoint block of the cell
pin passage** (Lemmas 15.17 and 13.19): for a word `U` of the cell whose letters of charge `±1` are the host
word of four wire pairs, `M_L(x', x) M_R(y', y) = (B^U_((x, y) (x', y')))ᴴ`, on the coordinates of the host word. -/
theorem hostPairMoves_inl_mul_cellPairPassMat (U : Detectors.Alpha.AWords (LObjY))
    (hU : chargedPair period 0 ++ (chargedPair period 0 ++ (chargedPair period 0 ++ chargedPair period 0)) =
      wireKept period ((AlphY).rword U)) (x x' : S.outer.X false) (y y' : S.outer.X true) :
    X.hostPairMoves R E (Sum.inl false) x' x * X.hostPairMoves R E (Sum.inl true) y' y =
      (((passageBlock (cellPairPassMat Y U) (x, y) (x', y')).submatrix (cellKeptEquiv Y U)
          (cellKeptEquiv Y U)).submatrix
        (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) hU))
        (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) hU)))ᴴ := by
  have e1 := ResolvedChargedData.hostPairMoves_inl Dt L R X E false x' x
  have e2 := ResolvedChargedData.hostPairMoves_inl Dt L R X E true y' y
  have hc := outer_blocks_commute (oldWordCarrier S (chargedPair period 0 ++ (chargedPair period 0 ++
    (chargedPair period 0 ++ chargedPair period 0)))) x x' y y'
  rw [oldWordCarrier_pass false, oldWordCarrier_pass true] at hc
  have c1 := passageBlock_listCable_cast (fun a => (chargedDCarrier period S.V S.W a).pass false) hU x x'
  have c2 := passageBlock_listCable_cast (fun a => (chargedDCarrier period S.V S.W a).pass true) hU y y'
  have hb : (passageBlock (cellPairPassMat Y U) (x, y) (x', y')).submatrix (cellKeptEquiv Y U) (cellKeptEquiv Y U) =
      passageBlock (listCable (fun a => (chargedDCarrier period S.V S.W a).pass false)
          (wireKept period ((AlphY).rword U))) x x' *
        passageBlock (listCable (fun a => (chargedDCarrier period S.V S.W a).pass true)
          (wireKept period ((AlphY).rword U))) y y' :=
    (cellPairPassMat_block Y U x x' y y').trans (congrArg₂ HMul.hMul
      (congrArg (fun A => passageBlock A x x') (oldWordCarrier_pass false (wireKept period ((AlphY).rword U))))
      (congrArg (fun A => passageBlock A y y') (oldWordCarrier_pass true (wireKept period ((AlphY).rword U)))))
  refine (congrArg₂ HMul.hMul e1 e2).trans ?_
  refine (Matrix.conjTranspose_mul _ _).symm.trans (congrArg Matrix.conjTranspose ?_)
  refine hc.symm.trans ?_
  refine (congrArg₂ HMul.hMul c1 c2).trans ?_
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ?_
  exact congrArg (fun M => M.submatrix
    (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) hU))
    (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) hU))) hb.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
