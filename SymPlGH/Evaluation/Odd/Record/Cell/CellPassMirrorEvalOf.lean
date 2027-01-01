module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassMirrorRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSelfMate
public import SymPlGH.Evaluation.Odd.Record.PassMirrorEvalOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The evaluation form of the mirror of the passages of a block at the record (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

The realized bends of the passages of a block through `W` and `Wᵛ` agree as opened maps
(`RNatCell.cellPassMirror_opened`). The realized Frobenius form of the vacuum is the nested cap of the block word cut by
`e_b` on both legs (`CellVacFormCap`), `e_b` is its own mate (`RNatCell.cellVacSelfMate_of`), self-adjoint and
idempotent, and the realized passages absorb `e_b` on the block (`RNatCell.cellBlockPass_absorb`); so the readings
satisfy the evaluation form of the mirror of the passages (`RNatCell.cellPassMirrorEval_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.cw Notation.WY Notation.padIncl_2 Notation.posY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2
  Notation.sY Notation.dB Notation.AWY Notation.Rb_3 Notation.lawsb_3 Notation.Wl Notation.WT_WF_etc Notation.RN
  Notation.PBn

/-- **The realized passage of a block absorbs the realized projection of the block** (Lemma 15.17): the passage after
`e_b` beside the letter is the passage. -/
theorem cellBlockPass_absorb (b x : Bool) :
    RecordDatum.ocomp (RLaws) (cellBlockPass Y N R' X E hK hO b x)
        (RecordDatum.otensor (RLaws) (cellVacIdRec Y N R' X E hK hO b) (RecordDatum.oid (RLaws) [cw x])) =
      cellBlockPass Y N R' X E hK hO b x := by
  have hP := blockPassMap_actual Y b x
  have h0 : InducedCategory.Hom.hom (𝟙 (blockWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have h1 : InducedCategory.Hom.hom (𝟙 (wireListWord Y [x])) ∈ (EActY).actual := (EActY).id_mem _
  have hT := actual_tensorHom_cell Y h0 h1
  have e1 := ocomp_realNat Y N R' X E hK hO hT hP
  have e2 := realNat_of_eq Y N R' X E hK hO
    (show (𝟙 (blockWord Y b) ⊗ₘ 𝟙 (wireListWord Y [x])) ≫ blockPassMap Y b x = blockPassMap Y b x by
      rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]) ((EActY).comp_mem hT hP) hP
  have e3 := realNat_tensorHom Y N R' X E hK hO h0 h1
  have e4 := realNat_id_wireSingle Y N R' X E hK hO x
  have e5 := cellBlockPass_eq_ocast Y N R' X E hK hO b x
  have cB : cellWord Y N R' X E (blockWord Y b) = [cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)] :=
    cellWord_BW Y N R' X E b
  have cX : cellWord Y N R' X E (wireListWord Y [x]) = [cw x] :=
    congrArg (List.map (cw)) (rword_wireListWord Y [x])
  have hf : HEq (RecordDatum.otensor (RLaws) (cellVacIdRec Y N R' X E hK hO b) (RecordDatum.oid (RLaws) [cw x]))
      (realNat Y N R' X E hK hO (𝟙 (blockWord Y b) ⊗ₘ 𝟙 (wireListWord Y [x])) hT) :=
    (RecordDatum.heq_otensor (laws := RLaws) cB.symm cB.symm cX.symm cX.symm HEq.rfl
      ((RecordDatum.heq_oid (laws := RLaws) cX.symm).trans (heq_of_eq e4.symm))).trans
      ((RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq e3.symm))
  have hg : HEq (cellBlockPass Y N R' X E hK hO b x)
      (realNat Y N R' X E hK hO (blockPassMap Y b x) hP) :=
    (heq_of_eq e5).trans (RecordDatum.heq_ocast _ _ _)
  refine eq_of_heq ((RecordDatum.heq_ocomp (laws := RLaws) ((congrArg₂ (· ++ ·) cB cX).symm.trans
    (cellWord_tensor Y N R' X E _ _)) (cellWord_tensor Y N R' X E _ _) (cellWord_tensor Y N R' X E _ _) hg hf).trans
    ((heq_of_eq (e1.trans e2)).trans ((RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq e5.symm))))

/-- **The realized Frobenius form of the vacuum of a block is the nested cap of the block word cut by `e_b`**: the
form `CellVacFormCap` for the scaled Frobenius form. -/
theorem realNat_FB_eq (snake : (Rn).Snake) (b : Bool) (hcX : CellVacFormCap Y N R' X E hK hO snake b) :
    RN (FB b) (FB_actual Y b) = RecordDatum.ocomp (RLaws) (PBn).cap (RecordDatum.otensor (RLaws)
      (cellVacIdRec Y N R' X E hK hO b) (cellVacIdRec Y N R' X E hK hO b)) := by
  unfold CellVacFormCap at hcX
  exact eq_of_heq ((heq_of_eq (realNat_of_eq Y N R' X E hK hO (Y.cellVacForm_eq b) (FB_actual Y b)
    (cellVacForm₀_actual Y b))).trans ((RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq hcX)))

/-- **The evaluation form of the mirror of the passages of a block at the record** (Lemmas 15.16 and 15.17): from the
naturality of the realized passages and of the realized projection, and the realized form of the vacuum as the nested
cap of the block word cut by `e_b`. -/
theorem cellPassMirrorEval_of (snake : (Rn).Snake) (b : Bool)
    (hNT : CellNatural Y N R' X E (blockPassMap Y b true)) (hNF : CellNatural Y N R' X E (blockPassMap Y b false))
    (hNe : CellNatural Y N R' X E (𝟙 (blockWord Y b))) (hcX : CellVacFormCap Y N R' X E hK hO snake b) :
    CellPassMirrorEval Y N R' X E hK hO snake b := by
  have h1 : InducedCategory.Hom.hom (𝟙 (blockWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have he : (Rn).OBimod (RLaws) (cellVacIdRec Y N R' X E hK hO b) := obimod_realNat Y N R' X E hK hO h1 hNe
  have hee : RecordDatum.ocomp (RLaws) (cellVacIdRec Y N R' X E hK hO b) (cellVacIdRec Y N R' X E hK hO b) =
      cellVacIdRec Y N R' X E hK hO b :=
    (ocomp_realNat Y N R' X E hK hO h1 h1).trans (realNat_of_eq Y N R' X E hK hO (Category.id_comp _) _ h1)
  have hea : RecordDatum.oadj (RLaws) (cellVacIdRec Y N R' X E hK hO b) = cellVacIdRec Y N R' X E hK hO b :=
    (oadj_realNat Y N R' X E hK hO h1 ((EActY).adjoint_mem h1)).trans
      (realNat_of_eq Y N R' X E hK hO ((AWY).adjoint_id (blockWord Y b)) _ h1)
  have hEt := cellVacSelfMate_of Y N R' X E hK hO snake b hNe hcX
  unfold CellVacSelfMate at hEt
  have hF := realNat_FB_eq Y N R' X E hK hO snake b hcX
  have hΩ := cellPassMirror_opened Y N R' X E hK hO b
  have hD := cellBlockPass_absorb Y N R' X E hK hO b true
  have hE := cellBlockPass_absorb Y N R' X E hK hO b false
  have hcD := obimod_cellBlockPass Y N R' X E hK hO b true hNT
  have hcE := obimod_cellBlockPass Y N R' X E hK hO b false hNF
  unfold CellPassMirrorEval
  exact RecordDatum.OPairing.passMirrorEval_of_opened (RLaws) snake (cw true) rfl
    (X.adjoinWireDatum_pivotalBends' E false) hcD hcE he hee hea hD hE hEt hF hΩ

end RNatCell

end SymPlGH.Evaluation.Odd.Record
