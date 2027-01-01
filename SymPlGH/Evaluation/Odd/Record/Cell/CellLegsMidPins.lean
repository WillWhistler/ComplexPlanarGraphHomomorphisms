module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireRealize
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterImageMoves
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The moves of the pins through the dual wire letter are the adjoint pin blocks (Lemmas 13.19 and 15.17)

Lemmas 13.19 and 15.17.

The carrier of the dual wire letter `d = Wᵛ` of the datum with the wire is the left carrier `W_(N−1)` of the old codes
(`RNatCell.adjWireDual_block_inl`), as is the carrier of the pair passage of the cell through `Wᵛ`
(`cellPairPassMat_letter_true`). So the moves of the twisted pins through `d` (`letterMoves` of the two old codes)
are the adjoint blocks of the passage of the pins through `Wᵛ` (`RNatCell.letterMoves_pins_dW`): identification (c)
of the slice identity of Lemma 15.17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.LObjY Notation.EActY Notation.Rn Notation.Rb_3 Notation.lawsb_3 Notation.Cfc Notation.dW_2
  Notation.HB Notation.wT Notation.wF

set_option hygiene false in
local notation "PkP" s:max => (show Matrix
    (WordIdx (Rb).letterDim (([dW] : List (Fin (Rb).letters)) ++ [(Rb).dual dW]))
    (WordIdx (Rb).letterDim ((([dW] : List (Fin (Rb).letters)) ++ cellWord Y N R' X E H) ++
      (cellWord Y N R' X E H ++ [(Rb).dual dW]))) ℂ from
  ((Matrix.of fun z w => pairReadAll Y (Y.cellLegRW χ ⊗ₘ Y.cellLegLW χ) (s, z) (s, w)).submatrix
    (cellWordEquiv Y N R' X E (wT ⊗ wF)) (cellWordEquiv Y N R' X E ((wT ⊗ H) ⊗ (H ⊗ wF)))).submatrix
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y N R' X E (wT) (wF))))
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim)
      ((congrArg₂ (· ++ ·) (cellWord_tensor Y N R' X E (wT) H) (cellWord_tensor Y N R' X E H (wF))).trans
        (cellWord_tensor Y N R' X E (wT ⊗ H) (H ⊗ wF))))))

set_option hygiene false in
local notation "FkP" k:max s:max =>
  rightMulM (show Matrix (Rb).Reg ((Rb).Reg × (Rb).Reg) ℂ from Cd.compMul R'.ι)
    (((Rb).slotAction k).map X.L.complexEmbedding *ᵥ
  fun tP => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) tP ())

open scoped Notation.YB Notation.CBaseY

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

/-- **The passage of an old code through the dual wire letter is its passage through `W_(N−1)`.** -/
theorem adjWireDual_block_inl (o : Bool) (z h : (N.family.code (Sum.inl o)).H)
    (i j : Fin ((Rn).letterDim (X.cellWireLetter R' E true))) :
    passageBlock ((X.adjoinWireLetterCarrier R' E false (X.cellWireLetter R' E true)).pass (Sum.inl o)) z h i j =
      passageBlock ((S.W (period - 1)).pass o) z h (X.cellWireCoord R' E true i) (X.cellWireCoord R' E true j) := by
  have e := congrFun (congrFun (X.cellWireCarrier_pass R' E true (Sum.inl o))
    (X.cellWireCoord R' E true i, z)) (h, X.cellWireCoord R' E true j)
  have hv : ((bif true then (-1 : ZMod period) else 1)).val = (Charged.KeptGrade.last period).1 :=
    Charged.negOne_val period
  have e3 := N.W'_pass_inl (Charged.KeptGrade.last period) o
  refine Eq.trans ?_ (e.trans ?_)
  · show (X.adjoinWireLetterCarrier R' E false (X.cellWireLetter R' E true)).pass (Sum.inl o) (i, z) (h, j) =
      reindexCarrierPassage (X.cellWireCoord R' E true).symm
        ((X.adjoinWireLetterCarrier R' E false (X.cellWireLetter R' E true)).pass (Sum.inl o))
        (X.cellWireCoord R' E true i, z) (h, X.cellWireCoord R' E true j)
    simp only [reindexCarrierPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.symm_apply_apply, Equiv.coe_refl, id_eq]
  · rw [hv, e3, FrobCodeFamily.Carrier.unitC_pass]
    erw [successiveCarrierPassage_literal_right]
    simp only [reindexCarrierPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.coe_refl, id_eq]
    rfl

/-- **The moves of the twisted pins through the dual wire letter are the adjoint blocks of the passage of the pins
through `Wᵛ`** (Lemmas 13.19 and 15.17; identification (c) of Lemma 15.17): on the coordinates of the letter,
`B^L_(t'₁ t₁)† B^R_(t'₂ t₂)† = (B_(t' t))†`. -/
theorem letterMoves_pins_dW (t t' : oneSlotPt S) (x y : WordIdx (Rn).letterDim [X.cellWireLetter R' E true]) :
    (X.letterMoves R' E false (X.cellWireLetter R' E true) (Sum.inl false) t.1 t'.1 *
        X.letterMoves R' E false (X.cellWireLetter R' E true) (Sum.inl true) t.2 t'.2) x y =
      (cellWvPinBlock Y t' t)ᴴ (X.cellWireCoord R' E true x.1) (X.cellWireCoord R' E true y.1) := by
  simp only [Matrix.mul_apply, ResolvedChargedData.letterMoves, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Equiv.prodPUnit_apply]
  have hL := fun m => adjWireDual_block_inl N R' X E false t'.1 t.1 m x.1
  have hR := fun m => adjWireDual_block_inl N R' X E true t'.2 t.2 y.1 m
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  simp only [hL, hR]
  rw [show cellPairPassMat Y (cellWv Y) = _ from cellPairPassMat_letter_true Y]
  have hc := outer_blocks_commute (S.W (period - 1)) t'.1 t.1 t'.2 t.2
  have hr : passageBlock ((pairPassage (S.W (period - 1))).submatrix (Prod.map (⇑(cellWireLetterEquiv Y true)) id)
      (Prod.map id ⇑(cellWireLetterEquiv Y true))) t' t
        ((cellWireLetterEquiv Y true).symm (X.cellWireCoord R' E true y.1))
        ((cellWireLetterEquiv Y true).symm (X.cellWireCoord R' E true x.1)) =
      (passageBlock ((S.W (period - 1)).pass false) t'.1 t.1 * passageBlock ((S.W (period - 1)).pass true) t'.2 t.2)
        (X.cellWireCoord R' E true y.1) (X.cellWireCoord R' E true x.1) := by
    simp only [passageBlock, Matrix.submatrix_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply]
    rfl
  rw [hr, hc, Matrix.mul_apply, star_sum]
  refine (Fintype.sum_equiv (X.cellWireCoord R' E true) _ _ fun m => ?_)
  rw [star_mul', mul_comm]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
