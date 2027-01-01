module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidPins
public import SymPlGH.Evaluation.Odd.Record.MidRecordMatch
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of the moved legs on a moved state in the middle, on the pair word (Lemma 15.17)

Lemmas 13.19 and 15.17.

The carrier of the dual wire letter `d = Wᵛ` of the datum with the wire passes a new code as its half-passage through
`W_(N−1)` (`RNatCell.adjWireDual_block_inr`). So the moves of the images of a new code through `d` are the adjoint
blocks of that half-passage on the coordinates of the wire letter (`RNatCell.letterMoves_new_dW`), as the moves of the
twisted pins are the adjoint pin blocks (`RNatCell.letterMoves_pins_dW`). With the pinned reading `P_t` of the moved
legs at a state in the middle, the action in the middle at the pin `t` (`RNatCell.PkP_midIns_mid`), the product of
`P_t` with the moved state `Σ_i (BF BY ⊗ (E_i ⊗ 1))`, `E_i` read on the opened word by weights `κ`, is entrywise the
reading `Σ_(t', w, p) κ(t', w, p) Act_(t, w) ((B_(t' t)† T(p₁, z)†) ⊗ 1)` on the pair word
(`RNatCell.legsMid_record_eq`).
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

/-- **The passage of a new code through the dual wire letter is its half-passage through `W_(N−1)`.** -/
theorem adjWireDual_block_inr (t₀ : N.τ) (z h : (N.family.code (Sum.inr t₀)).H)
    (i j : Fin ((Rn).letterDim (X.cellWireLetter R' E true))) :
    passageBlock ((X.adjoinWireLetterCarrier R' E false (X.cellWireLetter R' E true)).pass (Sum.inr t₀)) z h i j =
      passageBlock ((N.passW (Charged.KeptGrade.last period)).pass t₀) z h (X.cellWireCoord R' E true i)
        (X.cellWireCoord R' E true j) := by
  have e := congrFun (congrFun (X.cellWireCarrier_pass R' E true (Sum.inr t₀))
    (X.cellWireCoord R' E true i, z)) (h, X.cellWireCoord R' E true j)
  have hv : ((bif true then (-1 : ZMod period) else 1)).val = (Charged.KeptGrade.last period).1 :=
    Charged.negOne_val period
  have e3 := N.W'_pass_inr (Charged.KeptGrade.last period) t₀
  refine Eq.trans ?_ (e.trans ?_)
  · show (X.adjoinWireLetterCarrier R' E false (X.cellWireLetter R' E true)).pass (Sum.inr t₀) (i, z) (h, j) =
      reindexCarrierPassage (X.cellWireCoord R' E true).symm
        ((X.adjoinWireLetterCarrier R' E false (X.cellWireLetter R' E true)).pass (Sum.inr t₀))
        (X.cellWireCoord R' E true i, z) (h, X.cellWireCoord R' E true j)
    simp only [reindexCarrierPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.symm_apply_apply, Equiv.coe_refl, id_eq]
  · rw [hv, e3, FrobCodeFamily.Carrier.unitC_pass]
    erw [successiveCarrierPassage_literal_right]
    simp only [reindexCarrierPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.coe_refl, id_eq]
    rfl

/-- **The moves of the images of a new code through the dual wire letter are the adjoint blocks of its half-passage
through `W_(N−1)`** (Lemmas 13.19 and 15.17). -/
theorem letterMoves_new_dW (t₀ : N.τ) (z z' : (N.family.code (Sum.inr t₀)).H)
    (x y : WordIdx (Rn).letterDim [X.cellWireLetter R' E true]) :
    X.letterMoves R' E false (X.cellWireLetter R' E true) (Sum.inr t₀) z z' x y =
      (passageBlock ((N.passW (Charged.KeptGrade.last period)).pass t₀) z' z)ᴴ (X.cellWireCoord R' E true x.1)
        (X.cellWireCoord R' E true y.1) := by
  simp only [ResolvedChargedData.letterMoves, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Equiv.prodPUnit_apply]
  rw [adjWireDual_block_inr N R' X E t₀ z' z y.1 x.1]

set_option hygiene false in
local notation "WHH" => cellWord Y N R' X E H ++ cellWord Y N R' X E H

set_option hygiene false in
local notation "HzN" => (N.family.code (Sum.inr t₀)).H

/-- **The reading of the moved legs on a moved state in the middle, on the pair word** (Lemma 15.17): the
product of the pinned reading `P_t` with the state `Σ_i (BF BY ⊗ (E_i ⊗ 1))`, moved through `d` by the twisted pins and
a new code `t₀`, `E_i` read on the opened word by weights `κ`, is entrywise
`Σ_(t', w, p) κ(t', w, p) Act_(t, w) ((B_(t' t)† T(p₁, z)†) ⊗ 1)` on the pair word. -/
theorem legsMid_record_eq {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hH : cellWireWords Y H) (hχ : χ.hom ∈ (EActY).actual) (t : oneSlotPt S) (t₀ : N.τ) (z : HzN) {K : Type}
    [Fintype K] (Ec : (oneSlotPt S × HzN) × K → Matrix (WordIdx (Rb).letterDim (WHH)) (WordIdx (Rb).letterDim []) ℂ)
    (κ : oneSlotPt S → WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (H ⊗ H)) → HzN × K → ℂ)
    (hEc : ∀ i w u, Ec i w u = κ i.1.1 ((cellKeptEquiv Y (H ⊗ H)).symm ((cellAppendEquiv Y H H).symm
      (cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim (cellWord Y N R' X E H) (cellWord Y N R' X E H) w).1,
        cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim (cellWord Y N R' X E H) (cellWord Y N R' X E H)
          w).2))) (i.1.2, i.2))
    (r : WordIdx (Rb).letterDim (([dW] : List (Fin (Rb).letters)) ++ [(Rb).dual dW]))
    (c : WordIdx (Rb).letterDim (([dW] : List (Fin (Rb).letters)) ++ ([] ++ [(Rb).dual dW]))) :
    (PkP t * ∑ i : (oneSlotPt S × HzN) × K,
      (((X.letterMoves R' E false dW (Sum.inl false) t.1 i.1.1.1 *
          X.letterMoves R' E false dW (Sum.inl true) t.2 i.1.1.2) *
          X.letterMoves R' E false dW (Sum.inr t₀) z i.1.2) ⊗ₖ
        (Ec i ⊗ₖ
          (1 : Matrix (WordIdx (Rb).letterDim [(Rb).dual dW]) (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ)).submatrix
          (appendEquiv (Rb).letterDim (WHH) [(Rb).dual dW]) (appendEquiv (Rb).letterDim [] [(Rb).dual dW])).submatrix
        ((Equiv.cast (congrArg (WordIdx (Rb).letterDim)
            (RecordDatum.midIns_word [dW] (cellWord Y N R' X E H) (cellWord Y N R' X E H) [(Rb).dual dW]).symm)).trans
          (appendEquiv (Rb).letterDim [dW] ((WHH) ++ [(Rb).dual dW])))
        (appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW]))) r c =
      (∑ t', ∑ w', ∑ p : HzN × K, κ t' w' p •
        (cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (t, w') *
          (((cellWvPinBlock Y t' t)ᴴ * (passageBlock ((N.passW (Charged.KeptGrade.last period)).pass t₀) p.1 z)ᴴ) ⊗ₖ
            (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))))
        (cellMidEW Y (cellWordEquiv Y N R' X E (wT ⊗ wF)
          (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y N R' X E (wT) (wF))) r)))
        (cellWireLetterEquiv Y true (cellWordEquiv Y N R' X E (wT)
            ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun c).1),
          cellWEquiv Y (cellWordEquiv Y N R' X E (wF) ((appendEquiv (Rb).letterDim [] [(Rb).dual dW]).toFun
            ((appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])).toFun c).2).2)) := by
  have hBF : ∀ (t' : oneSlotPt S) (x y : WordIdx (Rb).letterDim [dW]),
      (X.letterMoves R' E false dW (Sum.inl false) t.1 t'.1 * X.letterMoves R' E false dW (Sum.inl true) t.2 t'.2) x y =
        (cellWvPinBlock Y t' t)ᴴ (cellWireLetterEquiv Y true (cellWordEquiv Y N R' X E (wT) x))
          (cellWireLetterEquiv Y true (cellWordEquiv Y N R' X E (wT) y)) :=
    fun t' x y => letterMoves_pins_dW Y N R' X E t t' x y
  have hBY : ∀ (z' : HzN) (x y : WordIdx (Rb).letterDim [dW]),
      X.letterMoves R' E false dW (Sum.inr t₀) z z' x y =
        (passageBlock ((N.passW (Charged.KeptGrade.last period)).pass t₀) z' z)ᴴ
          (cellWireLetterEquiv Y true (cellWordEquiv Y N R' X E (wT) x))
          (cellWireLetterEquiv Y true (cellWordEquiv Y N R' X E (wT) y)) :=
    fun z' x y => letterMoves_new_dW N R' X E t₀ z z' x y
  have hP := fun r a w v => PkP_midIns_mid Y N R' X E χ hH hχ t r a w v
  have h := mid_record_match (Rw := WordIdx (Rb).letterDim (([dW] : List (Fin (Rb).letters)) ++ [(Rb).dual dW]))
    ((Equiv.cast (congrArg (WordIdx (Rb).letterDim)
            (RecordDatum.midIns_word [dW] (cellWord Y N R' X E H) (cellWord Y N R' X E H) [(Rb).dual dW]).symm)).trans
          (appendEquiv (Rb).letterDim [dW] ((WHH) ++ [(Rb).dual dW])))
    (appendEquiv (Rb).letterDim (WHH) [(Rb).dual dW])
    (appendEquiv (Rb).letterDim [dW] ([] ++ [(Rb).dual dW])) (appendEquiv (Rb).letterDim [] [(Rb).dual dW])
    (PkP t)
    (fun t' : oneSlotPt S => X.letterMoves R' E false dW (Sum.inl false) t.1 t'.1 *
      X.letterMoves R' E false dW (Sum.inl true) t.2 t'.2)
    (fun z' : HzN => X.letterMoves R' E false dW (Sum.inr t₀) z z') Ec
    (fun w' => cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (t, w'))
    (fun r => cellMidEW Y (cellWordEquiv Y N R' X E (wT ⊗ wF)
          (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y N R' X E (wT) (wF))) r)))
    ((cellWordEquiv Y N R' X E (wT)).trans (cellWireLetterEquiv Y true))
    (fun v => cellWEquiv Y (cellWordEquiv Y N R' X E (wF) v))
    (((appendEquiv (Rb).letterDim (cellWord Y N R' X E H) (cellWord Y N R' X E H)).trans
      ((cellWordEquiv Y N R' X E H).prodCongr (cellWordEquiv Y N R' X E H))).trans
      ((cellAppendEquiv Y H H).symm.trans (cellKeptEquiv Y (H ⊗ H)).symm))
    hP (fun t' => (cellWvPinBlock Y t' t)ᴴ) hBF
    (fun z' => (passageBlock ((N.passW (Charged.KeptGrade.last period)).pass t₀) z' z)ᴴ) hBY κ hEc r c
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
