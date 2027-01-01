module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidActChart
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterImageMoves
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The twisted pins and the cut images of a code moved through the dual wire letter (Lemmas 13.19 and 15.17)

See Lemmas 13.19 and 15.17.

At the frame points of the last two slots moved by the slot twist `g`, the products of the lifted place images are the
twisted pins `F_t` (`RNatCell.placeLifts_mul_eq_twistedPin`), and the products of the two place images with a cut image
of a third code move through any letter of the datum with the wire by the adjoint passage blocks of the three codes
(`ResolvedChargedData.rightCutMat_adjoinWireLetter_pinImage`). So `F_t R(c y_J(z))` moves through `d = Wᵛ` by the
products of the blocks of the two old codes at the two points of `t` and of the third code at `z`
(`RNatCell.rightCutMat_twistedPin_cutImage`): the moves `hB` of the middle action of the moved legs.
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

set_option maxHeartbeats 400000 in
/-- **A twisted pin and a cut image moved through the dual wire letter** (Lemmas 13.19 and 15.17):
at the frame points of
the last two slots moved by `g`, `F_t R(c y_J(z))` moves through `d` by the products of the adjoint passage blocks of
the two old codes at the two points of `t` and of the code `sJ` at `z`. -/
theorem rightCutMat_twistedPin_cutImage (g : (Rb).Perms) (jL jR jJ : Cd.PlaceQ)
    (hjL : jL = cellPlace Y N R' X E g 0) (hjR : jR = cellPlace Y N R' X E g 1)
    (yL : (N.family.code (Sum.inl false)).H → (Rb).Reg → X.L.K)
    (hyL : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
    (yR : (N.family.code (Sum.inl true)).H → (Rb).Reg → X.L.K)
    (hyR : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
    (sJ : Bool ⊕ N.τ) (yJ : (N.family.code sJ).H → (Rb).Reg → X.L.K)
    (hyJ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨sJ, h⟩ jJ t ())
    {c : (Rb).Reg → X.L.K}
    (hc : (Rn).SlotComm (wordPassage ((Rn).refPassage (X.adjoinWireDatum_laws E false)) [dW]) ((Rn).rightMul c))
    (t : oneSlotPt S) (z : (N.family.code sJ).H) :
    RecordDatum.rightCutMat ((Rb).wordPassC (lawsb) [dW])
        (FkP g t * ((Rb).rightMul ((Rb).prod c (yJ z))).map X.L.complexEmbedding) =
      ∑ q : oneSlotPt S × (N.family.code sJ).H,
        (FkP g q.1 * ((Rb).rightMul ((Rb).prod c (yJ q.2))).map X.L.complexEmbedding) ⊗ₖ
          ((X.letterMoves R' E false dW (Sum.inl false) q.1.1 t.1 *
            X.letterMoves R' E false dW (Sum.inl true) q.1.2 t.2) * X.letterMoves R' E false dW sJ q.2 z) := by
  have hp : ∀ s : oneSlotPt S, ((Rb).rightMul ((Rb).prod (Rb).unit (yL s.1))).map X.L.complexEmbedding *
      ((Rb).rightMul ((Rb).prod (Rb).unit (yR s.2))).map X.L.complexEmbedding = FkP g s :=
    fun s => placeLifts_mul_eq_twistedPin Y N R' X E g jL jR hjL hjR yL hyL yR hyR s
  have hp' : ∀ s : oneSlotPt S, ((Rb).rightMul (yL s.1)).map X.L.complexEmbedding *
      ((Rb).rightMul (yR s.2)).map X.L.complexEmbedding = FkP g s := by
    intro s
    have h := hp s
    rwa [(Rb).prod_unit_left' (lawsb), (Rb).prod_unit_left' (lawsb)] at h
  have h8 : RecordDatum.rightCutMat ((Rb).wordPassC (lawsb) [dW])
      ((((Rb).rightMul (yL t.1)).map X.L.complexEmbedding * ((Rb).rightMul (yR t.2)).map X.L.complexEmbedding) *
        ((Rb).rightMul ((Rb).prod c (yJ z))).map X.L.complexEmbedding) =
      ∑ q : oneSlotPt S × (N.family.code sJ).H,
        ((((Rb).rightMul (yL q.1.1)).map X.L.complexEmbedding *
          ((Rb).rightMul (yR q.1.2)).map X.L.complexEmbedding) *
          ((Rb).rightMul ((Rb).prod c (yJ q.2))).map X.L.complexEmbedding) ⊗ₖ
          ((X.letterMoves R' E false dW (Sum.inl false) q.1.1 t.1 *
            X.letterMoves R' E false dW (Sum.inl true) q.1.2 t.2) * X.letterMoves R' E false dW sJ q.2 z) := by
    kernel_exact ResolvedChargedData.rightCutMat_adjoinWireLetter_pinImage R' X E false
      (X.adjoinWireDatum_laws E false) dW (Sum.inl false) (Sum.inl true) sJ jL jR jJ yL hyL yR hyR yJ hyJ hc
      (t.1, t.2) z
  rw [← hp' t, h8]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hp' q.1]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
