module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidSliceZero
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidRecordZero
public import SymPlGH.Evaluation.Odd.Record.MidRecordMatch
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slice identity of the middle action of the legs at the first fused letter, on the record words (Lemma 15.17)

Lemma 15.17 and Section 13.

On the record words, the product of the pinned reading `P_t` of the moved legs with the state
`Σ_i (BF BY ⊗ (E_i ⊗ 1))` moved through `d` (the twisted pins and the comparison code at the first fused letter),
`E_i` the cup-weighted points of the opened word, is entrywise the action in the middle on the pair word
(`RNatCell.legsMid_record_eq`), which is `(r / c)` times the head slices times the adjoint slice of the action of the
comparison code by the legs (`RNatCell.legsMidSlice_zero`). So for a matrix `U` of a renumbering of the coordinates
of the pair word matching those of the record words, the slice identity `hsl` of the pinned comparison-code factor
holds with `X_(t z) = (SL_t θ_z†)` renumbered (`RNatCell.legsSlice_zero`).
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

set_option maxHeartbeats 400000 in
/-- **The slice identity of the pinned comparison-code factor at the first fused letter** (Lemma 15.17): for the state
with the cup-weighted points `r cup(z', h') emb((t', w), h')` of the opened word of `H H`,
moved through `d` by the twisted pins and the comparison code at the first fused letter, and a matrix `U` of a
renumbering `f` of the coordinates of the pair word whose composite with `e` is the identification of the record
words with the pair word, `P_t Σ_i (BF BY ⊗ (E_i ⊗ 1)) = (r / c) U X_(t z) U†` with
`X_(t z) = (SL_t θ_z†)` renumbered by `e`, `θ` the action of the comparison code by the legs scaled by `c`. -/
theorem legsSlice_zero {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) {c : ℂ} (hc : c ≠ 0)
    (hχ : χ.hom ∈ (EActY).actual) (hH : cellWireWords Y H)
    (hz : (AlphY).realize (cellLegL Y χ).hom ≫ lact (PosEY) _ = (AlphY).realize (cellLegL Y χ).hom)
    (hρ : ((NN).family.code (Sum.inr (RNatSort.comp 0))).PlaceAction
      (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 0))
    (r : ℂ) (Ec : (oneSlotPt S × Hc0) × Hc0 → Matrix (WordIdx (Rb).letterDim (WHH)) (WordIdx (Rb).letterDim []) ℂ)
    (hEc : ∀ i w u, Ec i w u = r * ((NN).family.code (Sum.inr (RNatSort.comp 0))).cup i.1.2 i.2 *
      (Dt (RNatSort.comp 0)).emb (cast (congrArg (openedIdx S) (hw 0)).symm (i.1.1,
        (cellKeptEquiv Y (H ⊗ H)).symm ((cellAppendEquiv Y H H).symm
          (cellWordEquiv Y (NN) R' X E H (appendEquiv (Rb).letterDim (cellWord Y (NN) R' X E H)
            (cellWord Y (NN) R' X E H) w).1,
          cellWordEquiv Y (NN) R' X E H (appendEquiv (Rb).letterDim (cellWord Y (NN) R' X E H)
            (cellWord Y (NN) R' X E H) w).2)))) i.2)
    {Wp : Type} [Fintype Wp] [DecidableEq Wp] (U : Matrix (YPb) Wp ℂ) (f : YPb → Wp)
    (hU : ∀ x u, U x u = if u = f x then 1 else 0) (e : Wp → Fin q × (Fin q × Unit))
    (hrow : ∀ x : YPb, e (f x) = cellMidEW Y (cellWordEquiv Y (NN) R' X E (wT ⊗ wF)
      (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y (NN) R' X E (wT) (wF))) x)))
    (hcol : ∀ x : YPb, e (f x) =
      (cellWireLetterEquiv Y true (cellWordEquiv Y (NN) R' X E (wT)
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).1),
        cellWEquiv Y (cellWordEquiv Y (NN) R' X E (wF) ((appendEquiv (Rb).letterDim [] [(Rb).dual dW]).toFun
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).2).2)))
    (q : oneSlotPt S × Hc0) :
    PkP q.1 * ∑ i : (oneSlotPt S × Hc0) × Hc0,
      (((X.letterMoves R' E false dW (Sum.inl false) q.1.1 i.1.1.1 *
          X.letterMoves R' E false dW (Sum.inl true) q.1.2 i.1.1.2) *
          X.letterMoves R' E false dW (Sum.inr (RNatSort.comp 0)) q.2 i.1.2) ⊗ₖ
        (Ec i ⊗ₖ
          (1 : Matrix (WordIdx (Rb).letterDim [(Rb).dual dW]) (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ)).submatrix
          (appendEquiv (Rb).letterDim (WHH) [(Rb).dual dW]) (appendEquiv (Rb).letterDim [] [(Rb).dual dW])).submatrix
        ((Equiv.cast (congrArg (WordIdx (Rb).letterDim)
            (RecordDatum.midIns_word [dW] (cellWord Y (NN) R' X E H) (cellWord Y (NN) R' X E H)
              [(Rb).dual dW]).symm)).trans
          (appendEquiv (Rb).letterDim [dW] ((WHH) ++ [(Rb).dual dW])))
        (appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])) =
      (r / c) • (U * ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) q.1.1)ᴴ *
        (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) q.1.2)ᴴ *
        (placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 0) q.2)ᴴ).submatrix e e *
          Uᴴ) := by
  ext x y
  have h1 := legsMid_record_eq Y (NN) R' X E χ hH hχ q.1 (RNatSort.comp 0) q.2 Ec
    (fun t' w' (p : Hc0 × Hc0) => r * ((NN).family.code (Sum.inr (RNatSort.comp 0))).cup p.1 p.2 *
      (Dt (RNatSort.comp 0)).emb (cast (congrArg (openedIdx S) (hw 0)).symm (t', w')) p.2) hEc x y
  have h2 := legsMidSlice_zero Y L χ hw hc hχ hH hz hρ r q.1 q.2
  have h3 := selectMat_conj_apply U f hU
    (((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) q.1.1)ᴴ *
      (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) q.1.2)ᴴ *
      (placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 0) q.2)ᴴ).submatrix e e) x y
  refine h1.trans ((congrFun (congrFun h2 _) _).trans ?_)
  exact congrArg (fun v => (r / c) * v) ((congrArg₂ (((placeSlice (ResolvedChargedData.headAction (Dt := Dt)
    (L := L) (copiedPt S) false 0) q.1.1)ᴴ *
      (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) q.1.2)ᴴ *
      (placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 0) q.2)ᴴ))
    (hrow x) (hcol y)).symm.trans h3.symm)

/-- The coordinates of the record pair word `[d, dᵛ]` read on the pair word are those of the middle action. -/
theorem record_pairCoord_row
    (h : [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true] =
      [RecordDatum.wireDual, RecordDatum.wire]) (x : YPb) :
    (show Fin q × (Fin q × Unit) from (Equiv.cast (congrArg (WordIdx (Rb).letterDim) h) x)) =
      cellMidEW Y (cellWordEquiv Y (NN) R' X E (wT ⊗ wF)
      (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y (NN) R' X E (wT) (wF))) x)) := rfl

/-- The coordinates of the record pair word `[d, dᵛ]` read on the pair word are those of the moves and the last
letter. -/
theorem record_pairCoord_col
    (h : [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true] =
      [RecordDatum.wireDual, RecordDatum.wire]) (x : YPb) :
    (show Fin q × (Fin q × Unit) from (Equiv.cast (congrArg (WordIdx (Rb).letterDim) h) x)) =
      (cellWireLetterEquiv Y true (cellWordEquiv Y (NN) R' X E (wT)
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).1),
        cellWEquiv Y (cellWordEquiv Y (NN) R' X E (wF) ((appendEquiv (Rb).letterDim [] [(Rb).dual dW]).toFun
          ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun x).2).2)) := rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
