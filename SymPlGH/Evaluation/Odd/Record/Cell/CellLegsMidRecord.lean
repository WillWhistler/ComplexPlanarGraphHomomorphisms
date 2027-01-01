module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidActChart
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidRead
public import SymPlGH.Evaluation.Odd.Record.MidIdxSplit
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRightRecord
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned reading of the moved legs at a state inserted in the middle, on the record words (Lemma 15.17)

Lemmas 13.19 and 15.17.

The coordinates of a juxtaposed record word of the cell read on the base word of the tensor product are the pairs of
coordinates of the two record words (`RNatCell.cellWordEquiv_cast_append_apply`). So the pinned reading `P_t` of the
moved legs `cellLegRW χ ⊗ cellLegLW χ`, renumbered on the record words, at the coordinate of `[d] ((x y) [dᵛ])` with
`a` on `d`, `w` on the middle record word `x y` and `v` on `dᵛ`, is the pinned reading at the coordinates
`((a, w₁), (w₂, v))` of the base words (`RNatCell.PkP_midIns_apply`), and so the pinned reading of the action in the
middle of the legs `cellMidTheta (cellLegR χ) (cellLegL χ)` at `(a, (w₁, w₂), v)` (`RNatCell.PkP_midIns_mid`).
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

/-- **The coordinates of a juxtaposed record word, pointwise.** -/
theorem cellWordEquiv_cast_append_apply {U U' : Detectors.Alpha.AWords (LObjY)} {v h : List (Fin (Rn).letters)}
    (hv : v = cellWord Y N R' X E U) (hh : h = cellWord Y N R' X E U') (hu : v ++ h = cellWord Y N R' X E (U ⊗ U'))
    (i : WordIdx (Rn).letterDim v) (j : WordIdx (Rn).letterDim h) :
    cellWordEquiv Y N R' X E (U ⊗ U') (cast (congrArg (WordIdx (Rn).letterDim) hu)
        ((appendEquiv (Rn).letterDim v h).symm (i, j))) =
      (cellAppendEquiv Y U U').symm (cellWordEquiv Y N R' X E U (cast (congrArg (WordIdx (Rn).letterDim) hv) i),
        cellWordEquiv Y N R' X E U' (cast (congrArg (WordIdx (Rn).letterDim) hh) j)) := by
  have e := congrArg (fun f : WordIdx (Rn).letterDim (v ++ h) ≃ _ => f ((appendEquiv (Rn).letterDim v h).symm (i, j)))
    (cellWordEquiv_cast_append Y N R' X E hv hh hu)
  simp only [Equiv.trans_apply, Equiv.cast_apply, RecordDatum.appendIdx, Equiv.apply_symm_apply,
    Equiv.prodCongr_apply, Prod.map_apply] at e
  exact e

/-- **The pinned reading of the moved legs on the record words at a state inserted in the middle** (Lemma 15.17): at
the coordinate of `[d] ((x y) [dᵛ])` with `a` on `d`, `w` on `x y` and `v` on `dᵛ`, it is the pinned reading at the
coordinates `((a, w₁), (w₂, v))` of the base words. -/
theorem PkP_midIns_apply {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) (t : oneSlotPt S)
    (r : WordIdx (Rb).letterDim (([dW] : List (Fin (Rb).letters)) ++ [(Rb).dual dW]))
    (a : WordIdx (Rb).letterDim [dW]) (w : WordIdx (Rb).letterDim (cellWord Y N R' X E H ++ cellWord Y N R' X E H))
    (v : WordIdx (Rb).letterDim [(Rb).dual dW]) :
    (PkP t) r (cast (congrArg (WordIdx (Rb).letterDim)
        (RecordDatum.midIns_word [dW] (cellWord Y N R' X E H) (cellWord Y N R' X E H) [(Rb).dual dW]))
        ((appendEquiv (Rb).letterDim [dW] ((cellWord Y N R' X E H ++ cellWord Y N R' X E H) ++ [(Rb).dual dW])).symm
          (a, (appendEquiv (Rb).letterDim (cellWord Y N R' X E H ++ cellWord Y N R' X E H) [(Rb).dual dW]).symm
            (w, v)))) =
      pairReadAll Y (Y.cellLegRW χ ⊗ₘ Y.cellLegLW χ)
        (t, cellWordEquiv Y N R' X E (wT ⊗ wF)
          (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y N R' X E (wT) (wF))) r))
        (t, (cellAppendEquiv Y (wT ⊗ H) (H ⊗ wF)).symm
          ((cellAppendEquiv Y (wT) H).symm (cellWordEquiv Y N R' X E (wT) a,
            cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim (cellWord Y N R' X E H)
              (cellWord Y N R' X E H) w).1),
          (cellAppendEquiv Y H (wF)).symm (cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim
            (cellWord Y N R' X E H) (cellWord Y N R' X E H) w).2, cellWordEquiv Y N R' X E (wF) v))) := by
  have hm := appendEquiv_midIns (Rb).letterDim [dW] (cellWord Y N R' X E H) (cellWord Y N R' X E H) [(Rb).dual dW]
    (RecordDatum.midIns_word [dW] (cellWord Y N R' X E H) (cellWord Y N R' X E H) [(Rb).dual dW]) a w v
  have hk := congrArg (appendEquiv (Rb).letterDim (([dW] : List (Fin (Rb).letters)) ++ cellWord Y N R' X E H)
    (cellWord Y N R' X E H ++ [(Rb).dual dW])).symm hm
  rw [Equiv.symm_apply_apply] at hk
  have hu : (([dW] : List (Fin (Rb).letters)) ++ cellWord Y N R' X E H) ++
      (cellWord Y N R' X E H ++ [(Rb).dual dW]) = cellWord Y N R' X E ((wT ⊗ H) ⊗ (H ⊗ wF)) :=
    (congrArg₂ (· ++ ·) (cellWord_tensor Y N R' X E (wT) H) (cellWord_tensor Y N R' X E H (wF))).trans
      (cellWord_tensor Y N R' X E (wT ⊗ H) (H ⊗ wF))
  have e1 : cellWordEquiv Y N R' X E ((wT ⊗ H) ⊗ (H ⊗ wF)) (cast (congrArg (WordIdx (Rb).letterDim) hu)
      (cast (congrArg (WordIdx (Rb).letterDim)
        (RecordDatum.midIns_word [dW] (cellWord Y N R' X E H) (cellWord Y N R' X E H) [(Rb).dual dW]))
        ((appendEquiv (Rb).letterDim [dW] ((cellWord Y N R' X E H ++ cellWord Y N R' X E H) ++
          [(Rb).dual dW])).symm (a, (appendEquiv (Rb).letterDim (cellWord Y N R' X E H ++ cellWord Y N R' X E H)
            [(Rb).dual dW]).symm (w, v))))) =
      (cellAppendEquiv Y (wT ⊗ H) (H ⊗ wF)).symm
          ((cellAppendEquiv Y (wT) H).symm (cellWordEquiv Y N R' X E (wT) a,
            cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim (cellWord Y N R' X E H)
              (cellWord Y N R' X E H) w).1),
          (cellAppendEquiv Y H (wF)).symm (cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim
            (cellWord Y N R' X E H) (cellWord Y N R' X E H) w).2, cellWordEquiv Y N R' X E (wF) v)) := by
    have s1 := congrArg (fun z => cellWordEquiv Y N R' X E ((wT ⊗ H) ⊗ (H ⊗ wF))
      (cast (congrArg (WordIdx (Rb).letterDim) hu) z)) hk
    have s2 := cellWordEquiv_cast_append_apply Y N R' X E (cellWord_tensor Y N R' X E (wT) H)
      (cellWord_tensor Y N R' X E H (wF)) hu
      ((appendEquiv (Rb).letterDim [dW] (cellWord Y N R' X E H)).symm (a, (appendEquiv (Rb).letterDim
        (cellWord Y N R' X E H) (cellWord Y N R' X E H) w).1))
      ((appendEquiv (Rb).letterDim (cellWord Y N R' X E H) [(Rb).dual dW]).symm ((appendEquiv (Rb).letterDim
        (cellWord Y N R' X E H) (cellWord Y N R' X E H) w).2, v))
    have s3 := cellWordEquiv_cast_append_apply Y N R' X E (U := wT) (U' := H) rfl rfl
      (cellWord_tensor Y N R' X E (wT) H) a
      (appendEquiv (Rb).letterDim (cellWord Y N R' X E H) (cellWord Y N R' X E H) w).1
    have s4 := cellWordEquiv_cast_append_apply Y N R' X E (U := H) (U' := wF) rfl rfl
      (cellWord_tensor Y N R' X E H (wF))
      (appendEquiv (Rb).letterDim (cellWord Y N R' X E H) (cellWord Y N R' X E H) w).2 v
    have s5 := s1.trans (s2.trans (congrArg₂ (fun i j => (cellAppendEquiv Y (wT ⊗ H) (H ⊗ wF)).symm (i, j)) s3 s4))
    kernel_exact s5
  exact congrArg (fun c => pairReadAll Y (Y.cellLegRW χ ⊗ₘ Y.cellLegLW χ)
    (t, cellWordEquiv Y N R' X E (wT ⊗ wF)
      (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y N R' X E (wT) (wF))) r)) (t, c)) e1

/-- **The pinned reading of the moved legs on the record words at a state inserted in the middle is the action in the
middle of the legs** (Lemma 15.17): at the coordinate of `[d] ((x y) [dᵛ])` with `a` on `d`, `w` on `x y`
and `v` on `dᵛ`, it is the entry of `cellMidAct (cellLegR χ) (cellLegL χ)` at the pin `t` and the opened coordinate of
`w`. -/
theorem PkP_midIns_mid {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hH : cellWireWords Y H) (hχ : χ.hom ∈ (EActY).actual) (t : oneSlotPt S)
    (r : WordIdx (Rb).letterDim (([dW] : List (Fin (Rb).letters)) ++ [(Rb).dual dW]))
    (a : WordIdx (Rb).letterDim [dW]) (w : WordIdx (Rb).letterDim (cellWord Y N R' X E H ++ cellWord Y N R' X E H))
    (v : WordIdx (Rb).letterDim [(Rb).dual dW]) :
    (PkP t) r (cast (congrArg (WordIdx (Rb).letterDim)
        (RecordDatum.midIns_word [dW] (cellWord Y N R' X E H) (cellWord Y N R' X E H) [(Rb).dual dW]))
        ((appendEquiv (Rb).letterDim [dW] ((cellWord Y N R' X E H ++ cellWord Y N R' X E H) ++ [(Rb).dual dW])).symm
          (a, (appendEquiv (Rb).letterDim (cellWord Y N R' X E H ++ cellWord Y N R' X E H) [(Rb).dual dW]).symm
            (w, v)))) =
      cellMidAct Y (cellLegR Y χ) (cellLegL Y χ)
        (t, (cellKeptEquiv Y (H ⊗ H)).symm ((cellAppendEquiv Y H H).symm
          (cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim (cellWord Y N R' X E H)
              (cellWord Y N R' X E H) w).1,
            cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim (cellWord Y N R' X E H)
              (cellWord Y N R' X E H) w).2)))
        (cellMidEW Y (cellWordEquiv Y N R' X E (wT ⊗ wF)
          (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y N R' X E (wT) (wF))) r)))
        (cellWireLetterEquiv Y true (cellWordEquiv Y N R' X E (wT) a),
          cellWEquiv Y (cellWordEquiv Y N R' X E (wF) v)) := by
  have e1 := PkP_midIns_apply Y N R' X E χ t r a w v
  have e2 := pairReadAll_legsW_tensor_apply Y χ hH hχ t t
    (cellWordEquiv Y N R' X E (wT ⊗ wF)
      (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y N R' X E (wT) (wF))) r))
    (cellWordEquiv Y N R' X E (wT) a)
    (cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim (cellWord Y N R' X E H) (cellWord Y N R' X E H) w).1)
    (cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim (cellWord Y N R' X E H) (cellWord Y N R' X E H) w).2)
    (cellWordEquiv Y N R' X E (wF) v)
  have c1 := (cellMidEW Y).symm_apply_apply (cellWordEquiv Y N R' X E (wT ⊗ wF)
      (cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y N R' X E (wT) (wF))) r))
  have c2 : (cellMidEU Y (H ⊗ H)).symm ((cellKeptEquiv Y (H ⊗ H)).symm ((cellAppendEquiv Y H H).symm
      (cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim (cellWord Y N R' X E H) (cellWord Y N R' X E H) w).1,
        cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim (cellWord Y N R' X E H) (cellWord Y N R' X E H)
          w).2)),
      (cellWireLetterEquiv Y true (cellWordEquiv Y N R' X E (wT) a),
        cellWEquiv Y (cellWordEquiv Y N R' X E (wF) v))) =
      (cellAppendEquiv Y (cellWv Y ⊗ (H ⊗ H)) (cellW Y)).symm ((cellAppendEquiv Y (cellWv Y) (H ⊗ H)).symm
        (cellWordEquiv Y N R' X E (wT) a, (cellAppendEquiv Y H H).symm
          (cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim (cellWord Y N R' X E H) (cellWord Y N R' X E H)
            w).1,
          cellWordEquiv Y N R' X E H (appendEquiv (Rb).letterDim (cellWord Y N R' X E H) (cellWord Y N R' X E H)
            w).2)), cellWordEquiv Y N R' X E (wF) v) := by
    simp only [cellMidEU, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk, Equiv.symm_symm, cellWEquiv, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    exact congrArg (fun z => (cellAppendEquiv Y (cellWv Y ⊗ (H ⊗ H)) (cellW Y)).symm
      ((cellAppendEquiv Y (cellWv Y) (H ⊗ H)).symm (z, _), _))
      ((cellWireLetterEquiv Y true).symm_apply_apply _)
  have e3 := congrArg₂ (fun A B => pairReadAll Y (cellMidTheta Y (cellLegR Y χ) (cellLegL Y χ)) (t, A) (t, B))
    c1.symm c2.symm
  kernel_exact e1.trans (e2.trans e3)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
