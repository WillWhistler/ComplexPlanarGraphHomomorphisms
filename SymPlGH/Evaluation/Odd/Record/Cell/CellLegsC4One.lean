module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsC4Zero
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidSliceOne
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slice identity of the middle action of the legs at the second fused letter, on the record words (Lemma 15.17)

Lemma 15.17 and Section 13.

On the record words the product of the pinned reading `P_t` with the state of the second comparison code moved through
`d` is entrywise the action in the middle on the pair word (`RNatCell.legsMid_record_eq`), which is `(r / c)` times the
head slices on the first fused letter times the adjoint slice at the second fused letter read along the unitary `u` of
the pair (`RNatCell.legsMidSlice_one`); the head slices on the second fused letter are those on the first read along
`u` (`RNatCell.headSlices_one`). So for a matrix `U` renumbered from `u`, the slice identity `hsl` of the pinned
comparison-code factor holds at the second fused letter with `X_(t z) = SL_t θ_z†` on its own pair word
(`RNatCell.legsSlice_one`).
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

open scoped Notation.NN_2 Notation.LObjY Notation.EActY Notation.Rn Notation.Rb_3 Notation.lawsb_3 Notation.Cfc_4
  Notation.dW_2 Notation.HB Notation.wT Notation.wF

set_option hygiene false in
local notation "PkP" s:max => (show Matrix
    (WordIdx (Rb).letterDim (([dW] : List (Fin (Rb).letters)) ++ [(Rb).dual dW]))
    (WordIdx (Rb).letterDim ((([dW] : List (Fin (Rb).letters)) ++ cellWord Y (NN) R' X E H) ++
      (cellWord Y (NN) R' X E H ++ [(Rb).dual dW]))) ℂ from
  ((Matrix.of fun z w => pairReadAll Y (Y.cellLegRW χ ⊗ₘ Y.cellLegLW χ) (s, z) (s, w)).submatrix
    (cellWordEquiv Y (NN) R' X E (wT ⊗ wF)) (cellWordEquiv Y (NN) R' X E ((wT ⊗ H) ⊗ (H ⊗ wF)))).submatrix
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y (NN) R' X E (wT) (wF))))
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim)
      ((congrArg₂ (· ++ ·) (cellWord_tensor Y (NN) R' X E (wT) H) (cellWord_tensor Y (NN) R' X E H (wF))).trans
        (cellWord_tensor Y (NN) R' X E (wT ⊗ H) (H ⊗ wF))))))

set_option hygiene false in
local notation "FkP" k:max s:max =>
  rightMulM (show Matrix (Rb).Reg ((Rb).Reg × (Rb).Reg) ℂ from Cd.compMul R'.ι)
    (((Rb).slotAction k).map X.L.complexEmbedding *ᵥ
  fun tP => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) tP ())

open scoped Notation.YB Notation.CBaseY Notation.AlphY Notation.PosEY


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) {Cd : (NN).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NN).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NN).charged) (NN).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NN).G (NN).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)


open scoped Notation.WHH_Hc0_2 Notation.YPb

set_option hygiene false in
local notation "Hc1" => (Dt (RNatSort.comp 1)).code.H

set_option hygiene false in
local notation "uP" => pairOneSrc (period := period) D

set_option hygiene false in
local notation "ρ1" => openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 1

set_option maxHeartbeats 400000 in
/-- **The slice identity of the pinned comparison-code factor at the second fused letter** (Lemma 15.17): for the
cup-weighted state of the second comparison code moved through `d` and a matrix `U` renumbered from the unitary `u`
of the second pair along coordinates `g` of the record pair word and `e` of the pair
word, `P_t Σ_i (BF BY ⊗ (E_i ⊗ 1)) = (r / c) U X_(t z) U†` with `X_(t z)` the head slices on the second fused letter
times the adjoint slice of the action of the comparison code by the legs scaled by `c`, renumbered by `e`. -/
theorem legsSlice_one (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) {c : ℂ} (hc : c ≠ 0)
    (hχ : χ.hom ∈ (EActY).actual) (hH : cellWireWords Y H)
    (hz : (AlphY).realize (cellLegL Y χ).hom ≫ lact (PosEY) _ = (AlphY).realize (cellLegL Y χ).hom)
    (hρ : ((NN).family.code (Sum.inr (RNatSort.comp 1))).PlaceAction (ρ1))
    (r : ℂ) (Ec : (oneSlotPt S × Hc1) × Hc1 → Matrix (WordIdx (Rb).letterDim (WHH)) (WordIdx (Rb).letterDim []) ℂ)
    (hEc : ∀ i w u, Ec i w u = r * ((NN).family.code (Sum.inr (RNatSort.comp 1))).cup i.1.2 i.2 *
      (Dt (RNatSort.comp 1)).emb (cast (congrArg (openedIdx S) (hw 1)).symm (i.1.1,
        (cellKeptEquiv Y (H ⊗ H)).symm ((cellAppendEquiv Y H H).symm
          (cellWordEquiv Y (NN) R' X E H (appendEquiv (Rb).letterDim (cellWord Y (NN) R' X E H)
            (cellWord Y (NN) R' X E H) w).1,
          cellWordEquiv Y (NN) R' X E H (appendEquiv (Rb).letterDim (cellWord Y (NN) R' X E H)
            (cellWord Y (NN) R' X E H) w).2)))) i.2)
    {Wp : Type} [Fintype Wp] [DecidableEq Wp] (U : Matrix (YPb) Wp ℂ) (g : YPb → Fin q × (Fin q × Unit))
    (e : Wp ≃ Fin q × (Fin q × Unit)) (hU : ∀ x w, U x w = uP (g x) (e w))
    (hrow : ∀ x : YPb, g x = cellMidEW Y (cellWordEquiv Y (NN) R' X E (wT ⊗ wF)
      (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y (NN) R' X E (wT) (wF))) x)))
    (hcol : ∀ x : YPb, g x =
      (cellWireLetterEquiv Y true (cellWordEquiv Y (NN) R' X E (wT)
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).1),
        cellWEquiv Y (cellWordEquiv Y (NN) R' X E (wF) ((appendEquiv (Rb).letterDim [] [(Rb).dual dW]).toFun
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).2).2)))
    (tz : oneSlotPt S × Hc1) :
    PkP tz.1 * ∑ i : (oneSlotPt S × Hc1) × Hc1,
      (((X.letterMoves R' E false dW (Sum.inl false) tz.1.1 i.1.1.1 *
          X.letterMoves R' E false dW (Sum.inl true) tz.1.2 i.1.1.2) *
          X.letterMoves R' E false dW (Sum.inr (RNatSort.comp 1)) tz.2 i.1.2) ⊗ₖ
        (Ec i ⊗ₖ
          (1 : Matrix (WordIdx (Rb).letterDim [(Rb).dual dW]) (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ)).submatrix
          (appendEquiv (Rb).letterDim (WHH) [(Rb).dual dW]) (appendEquiv (Rb).letterDim [] [(Rb).dual dW])).submatrix
        ((Equiv.cast (congrArg (WordIdx (Rb).letterDim)
            (RecordDatum.midIns_word [dW] (cellWord Y (NN) R' X E H) (cellWord Y (NN) R' X E H)
              [(Rb).dual dW]).symm)).trans
          (appendEquiv (Rb).letterDim [dW] ((WHH) ++ [(Rb).dual dW])))
        (appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])) =
      (r / c) • (U * ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 1) tz.1.1)ᴴ *
        (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 1) tz.1.2)ᴴ *
        (placeSlice (ρ1) tz.2)ᴴ).submatrix e e * Uᴴ) := by
  have hu1 := pairOneSrc_unitary (S := S) M
  have hu2 : (uP)ᴴ * uP = 1 := by
    unfold pairOneSrc
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, srcMat_iso M, srcMat_iso M, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  ext x y
  have h1 := legsMid_record_eq Y (NN) R' X E χ hH hχ tz.1 (RNatSort.comp 1) tz.2 Ec
    (fun t' w' (p : Hc1 × Hc1) => r * ((NN).family.code (Sum.inr (RNatSort.comp 1))).cup p.1 p.2 *
      (Dt (RNatSort.comp 1)).emb (cast (congrArg (openedIdx S) (hw 1)).symm (t', w')) p.2) hEc x y
  have h2 := legsMidSlice_one Y L χ hw hc hχ hH hz hρ hu1 hu2
    (fun y' c' => pairOneSrc_conj_pass L M hV (RNatSort.comp 1) y' c') r tz.1 tz.2
  have h3 := renumMat_conj_apply U (uP) g e hU
    ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 1) tz.1.1)ᴴ *
      (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 1) tz.1.2)ᴴ *
      (placeSlice (ρ1) tz.2)ᴴ) x y
  have h4 := conj_cut_adj (uP)
    ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) tz.1.1)ᴴ *
      (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) tz.1.2)ᴴ)
    ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 1) tz.1.1)ᴴ *
      (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 1) tz.1.2)ᴴ)
    (placeSlice (ρ1) tz.2) hu1 (headSlices_one L M hV tz.1)
  refine h1.trans ((congrFun (congrFun h2 _) _).trans ?_)
  have h5 := congrFun (congrFun h4 (g x)) (g y)
  have h6 := congrArg₂ (fun a b => ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
      false 0) tz.1.1)ᴴ * (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0)
      tz.1.2)ᴴ * (uP * placeSlice (ρ1) tz.2 * (uP)ᴴ)ᴴ) a b) (hrow x) (hcol y)
  exact congrArg (fun v => (r / c) * v) (h6.symm.trans (h5.symm.trans h3.symm))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
