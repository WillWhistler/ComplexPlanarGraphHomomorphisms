module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassMirrorWords
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartHchart
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRecordSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealNatCrossed
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireMapRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mirror of the passages of the blocks of the host at the record (Lemmas 15.16 and 15.17)

Lemma 15.17 (the realization at the record), Lemmas 15.16 and 15.17.

The realization at the record takes the two bends of the passages of a block through `W` and `Wᵛ`
(`RNatCell.cellPassMirror_words'`) to an identity of opened maps; with the realized cap of the letters the cap of
`d dᵛ`, the realized Frobenius form of the vacuum the nested cap of the block word cut by `e_b` (`CellVacFormCap`) and
`e_b` its own mate (`CellVacSelfMate`), it is the identity of the evaluations of the mirror of the passage, so the
adjoint of the mate of the adjoint of the realized passage through `dᵛ` is the realized passage through `d`, and with
the slot twists at every vacuum of the bent datum (the input `hpass` of `RecordVacua.turnBlockMirrorSame_of_parts`).
-/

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

/-- The realized adjoint of the passage of a block through a letter is the adjoint of the realized passage. -/
theorem heq_realNat_adjPass (b x : Bool) :
    HEq (RN ((AWY).adjoint (blockPassMap Y b x)) (blockPassMap_adjoint_actual Y b x))
      (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO b x)) := by
  have e1 := oadj_realNat Y N R' X E hK hO (blockPassMap_actual Y b x) (blockPassMap_adjoint_actual Y b x)
  have e2 := cellBlockPass_eq_ocast Y N R' X E hK hO b x
  refine (heq_of_eq e1.symm).trans
    (RecordDatum.heq_oadj (cellWord_tensor Y N R' X E _ _).symm (cellWord_tensor Y N R' X E _ _).symm ?_)
  exact (RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq e2.symm)

/-- The realized identity of a word of the wire is the opened identity. -/
theorem heq_realNat_id_wire (x : Bool) :
    HEq (RN (𝟙 (wireListWord Y [x])) ((EActY).id_mem _)) (RecordDatum.oid (RLaws) [cw x]) :=
  heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO x)

/-- The realized left unitor of a word is the realized identity of the word. -/
theorem heq_realNat_leftUnitor (U : Detectors.Alpha.AWords (LObjY)) :
    HEq (RN (λ_ U).hom ((EActY).leftUnitor_mem _)) (RN (𝟙 U) ((EActY).id_mem _)) := by
  have hr : (AlphY).realize (λ_ U).hom.hom = (AlphY).realize (InducedCategory.Hom.hom (𝟙 U)) := by
    refine (realize_leftUnitor_inv_comp (AlphY) (U := U) (W := U) (λ_ U).hom.hom).symm.trans ?_
    congr 1
    exact congrArg InducedCategory.Hom.hom (Iso.inv_hom_id (λ_ U))
  exact heq_of_eq (realMat_congr Y N R' X E hK hO (congrArg (cellTransportE Y) hr) _ _)

set_option hygiene false in
local notation "OT" => (FreeMonoidalCategory.of (Sum.inl true) : Detectors.Alpha.AWords (LObjY))

set_option hygiene false in
local notation "OF" => (FreeMonoidalCategory.of (Sum.inl false) : Detectors.Alpha.AWords (LObjY))

/-- The letters `Wᵛ W` as the words of the one-letter lists. -/
abbrev cellPadUnitorsT : (OT ⊗ OF : Detectors.Alpha.AWords (LObjY)) ⟶ WT ⊗ WF :=
  (ρ_ _).inv ⊗ₘ (ρ_ _).inv

/-- The pad unitors are actual. -/
theorem cellPadUnitorsT_actual : (cellPadUnitorsT Y).hom ∈ (EActY).actual :=
  actual_tensorHom_cell Y (actual_rightUnitorInv (EActY) _) (actual_rightUnitorInv (EActY) _)

set_option maxHeartbeats 1000000 in
/-- **The realized unitors of `Wᵛ W` into the one-letter words are the opened identity.** -/
theorem heq_realNat_cellPadUnitorsT :
    HEq (RN (cellPadUnitorsT Y) (cellPadUnitorsT_actual Y)) (RecordDatum.oid (RLaws) [cw true, cw false]) := by
  have e1 : (AlphY).rincl (wireListWord Y [true]) = 𝟙 _ := (rincl_wire Y [true]).trans (eqToHom_refl _ _)
  have e2 : (AlphY).rincl (wireListWord Y [false]) = 𝟙 _ := (rincl_wire Y [false]).trans (eqToHom_refl _ _)
  have hi : (cellPadUnitorsT Y).hom ≫ (AlphY).rincl (WT ⊗ WF) = (AlphY).rincl (OT ⊗ OF) := by
    change (cellPadUnitorsT Y).hom ≫ (((AlphY).rincl (wireListWord Y [true]) ⊗ₘ
      (AlphY).rincl (wireListWord Y [false])) ≫ ((ExtCY).appendIso _ _).inv) = _
    simp only [e1, e2]
    erw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
    rfl
  have h1 := congrArg (fun t => (EDagY).adjoint ((AlphY).rincl (OT ⊗ OF)) ≫ t) hi
  have h2 := rproj_wire Y (U := (OT ⊗ OF : Detectors.Alpha.AWords (LObjY))) ⟨rfl, rfl⟩
  have hr : (AlphY).realize (cellPadUnitorsT Y).hom = 𝟙 _ := by
    kernel_exact h1.trans h2
  have e := realNat_eq_realWire Y N R' X E hK hO (cellPadUnitorsT Y) (cellPadUnitorsT_actual Y) (𝟙 _)
    ((EActY).id_mem _) hr
  exact heq_of_eq (e.trans (realWire_id Y N R' X E hK hO [true, false] _))

/-- The cup of the wire read in the one-letter words. -/
abbrev cellLetterCup : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ WT ⊗ WF :=
  cellCupW Y ≫ cellPadUnitorsT Y

/-- The letter cup of the cell is actual. -/
theorem cellLetterCup_actual : (cellLetterCup Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (ExtCY).cup_actual (cellPadUnitorsT_actual Y)

set_option maxHeartbeats 1000000 in
/-- **The realized cup of the wire in the one-letter words is the opened cup of `d`.** -/
theorem heq_realNat_cellLetterCup :
    HEq (RN (cellLetterCup Y) (cellLetterCup_actual Y)) (RecordDatum.ocup (RLaws) (cw true)) := by
  have hcup : (cellCupW Y).hom ∈ (EActY).actual := (ExtCY).cup_actual
  have c := ocomp_realNat Y N R' X E hK hO hcup (cellPadUnitorsT_actual Y)
  have u : RN (cellCupW Y) hcup = RecordDatum.ocup (RLaws) (cw true) :=
    (realNat_eq_realNatAt Y N R' X E hK hO _ hcup).trans ((congrArg (fun ey => realNatAt Y N R' X E hK hO
      (cellCupW Y) hcup (cellWordEquiv Y N R' X E (𝟙_ _)) ey) (cellWordEquiv_cupWord Y N R' X E)).trans
      (realNatAt_cellCupW Y N R' X E hK hO))
  refine (heq_of_eq c.symm).trans ((RecordDatum.heq_ocomp rfl rfl rfl (heq_realNat_cellPadUnitorsT Y N R' X E hK hO)
    (heq_of_eq u)).trans (heq_of_eq ?_))
  exact RecordDatum.ocomp_oid_left (laws := RLaws) _ (RecordDatum.obimod_ocup (laws := RLaws) (cw true)).1

open scoped Notation.ExtY Notation.PassY Notation.XB

set_option maxHeartbeats 1000000 in
/-- The letter cup of the cell is natural for the block passages. -/
theorem cellLetterCup_natural (b : Bool) : (XB b).Natural (cellLetterCup Y) := by
  have h1 := DetectorPassage.natural_adjoint (X := XB b) (DetectorPassage.natural_rightUnitor
    (C := Detectors.Alpha.AWords (LObjY)) (FreeMonoidalCategory.of (Sum.inl true)))
  have h2 := DetectorPassage.natural_adjoint (X := XB b) (DetectorPassage.natural_rightUnitor
    (C := Detectors.Alpha.AWords (LObjY)) (FreeMonoidalCategory.of (Sum.inl false)))
  have h := DetectorPassage.natural_comp (blockPassCupNatural Y b) (DetectorPassage.natural_tensorHom h1 h2)
  kernel_exact h

/-- **The cap `W Wᵛ → 𝟙` of the one-letter words** as the adjoint of the cup of the wire in the one-letter words. -/
abbrev cellLetterCapC : WT ⊗ WF ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)) := (AWY).adjoint (cellLetterCup Y)

/-- The letter cap of the cell is natural for the block passages. -/
theorem cellLetterCapC_natural (b : Bool) : (XB b).Natural (cellLetterCapC Y) :=
  DetectorPassage.natural_adjoint (cellLetterCup_natural Y b)

set_option maxHeartbeats 800000 in
/-- **The two bends of the passages of a block through `W` and `Wᵛ` agree** (Lemmas 15.16 and 15.17): through the cap
of the one-letter words and the Frobenius form of the vacuum of the block, over the alphabet of the cell. -/
theorem cellPassMirror_wordsC (b : Bool) :
    ((AWY).adjoint (blockPassMap Y b true) ▷ (wireListWord Y [false] ⊗ blockWord Y b)) ≫
        (𝟙 _ ⊗≫ blockWord Y b ◁ (cellLetterCapC Y ▷ blockWord Y b) ⊗≫
          (((VacY) b).alg.mul ≫ (AWY).adjoint ((VacY) b).alg.unit)) =
      ((wireListWord Y [true] ⊗ blockWord Y b) ◁ (AWY).adjoint (blockPassMap Y b false)) ≫
        (𝟙 _ ⊗≫ wireListWord Y [true] ◁ ((((VacY) b).alg.mul ≫ (AWY).adjoint ((VacY) b).alg.unit) ▷
          wireListWord Y [false]) ⊗≫ cellLetterCapC Y) := by
  have hn := DetectorPassage.passMirror_hnat (X := XB b) (cellLetterCapC_natural Y b)
  have hf := cellBlockForm_flip Y b
  have hs : (𝟙 (blockWord Y b) ▷ blockWord Y b) ≫ (((VacY) b).alg.mul ≫ (AWY).adjoint ((VacY) b).alg.unit) =
      (blockWord Y b ◁ 𝟙 (blockWord Y b)) ≫ (((VacY) b).alg.mul ≫ (AWY).adjoint ((VacY) b).alg.unit) := by
    simp only [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]
  have hu : (AWY).adjoint (blockPassMap Y b true) ≫ blockPassMap Y b true =
      wireListWord Y [true] ◁ 𝟙 (blockWord Y b) := by
    simp only [MonoidalCategory.whiskerLeft_id]
    kernel_exact (XB b).unitary (wireListWord Y [true])
  have hu' : (AWY).adjoint (blockPassMap Y b false) ≫ blockPassMap Y b false =
      wireListWord Y [false] ◁ 𝟙 (blockWord Y b) := by
    simp only [MonoidalCategory.whiskerLeft_id]
    kernel_exact (XB b).unitary (wireListWord Y [false])
  have ha : (𝟙 (blockWord Y b) ▷ wireListWord Y [true]) ≫ blockPassMap Y b true = blockPassMap Y b true := by
    simp only [MonoidalCategory.id_whiskerRight, Category.id_comp]
  have ha' : (𝟙 (blockWord Y b) ▷ wireListWord Y [false]) ≫ blockPassMap Y b false = blockPassMap Y b false := by
    simp only [MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hb' : blockPassMap Y b false ≫ (wireListWord Y [false] ◁ 𝟙 (blockWord Y b)) =
      blockPassMap Y b false := by
    simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id]
  exact passMirror_eval (AWY) (blockPassMap Y b true) (blockPassMap Y b false) (𝟙 (blockWord Y b)) (cellLetterCapC Y)
    (((VacY) b).alg.mul ≫ (AWY).adjoint ((VacY) b).alg.unit) ((AWY).adjoint_id (blockWord Y b))
    (Category.id_comp (𝟙 (blockWord Y b))) hs hu hu' ha ha' hb' hn hf

set_option maxHeartbeats 800000 in
/-- **The two bends of the passages of a block agree**, in the form of tensor products of maps with the associators and
the unitors written out. -/
theorem cellPassMirror_wordsC' (b : Bool) :
    ((AWY).adjoint (blockPassMap Y b true) ⊗ₘ 𝟙 (WF ⊗ blockWord Y b)) ≫
      (α_ (blockWord Y b) WT (WF ⊗ blockWord Y b)).hom ≫
        (𝟙 (blockWord Y b) ⊗ₘ ((α_ WT WF (blockWord Y b)).inv ≫ (cellLetterCapC Y ⊗ₘ 𝟙 (blockWord Y b)) ≫
          (λ_ (blockWord Y b)).hom)) ≫ FB b =
      (𝟙 (WT ⊗ blockWord Y b) ⊗ₘ (AWY).adjoint (blockPassMap Y b false)) ≫
        (α_ WT (blockWord Y b) (blockWord Y b ⊗ WF)).hom ≫
        (𝟙 WT ⊗ₘ ((α_ (blockWord Y b) (blockWord Y b) WF).inv ≫ (FB b ⊗ₘ 𝟙 WF) ≫ (λ_ WF).hom)) ≫ cellLetterCapC Y := by
  have h := cellPassMirror_wordsC Y b
  calc _ = ((AWY).adjoint (blockPassMap Y b true) ▷ (WF ⊗ blockWord Y b)) ≫
        (𝟙 _ ⊗≫ blockWord Y b ◁ (cellLetterCapC Y ▷ blockWord Y b) ⊗≫ FB b) := by monoidal
    _ = _ := h
    _ = _ := by monoidal

/-- The realization of a composite is the composite of the realizations. -/
theorem heq_RN_comp {U V W : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ V} {g : V ⟶ W} (hf : f.hom ∈ (EActY).actual)
    (hg : g.hom ∈ (EActY).actual) (hfg : (f ≫ g).hom ∈ (EActY).actual) :
    HEq (RN (f ≫ g) hfg) (RecordDatum.ocomp (RLaws) (RN g hg) (RN f hf)) :=
  heq_of_eq (ocomp_realNat Y N R' X E hK hO hf hg).symm

/-- The realization of a tensor product is the tensor product of the realizations. -/
theorem heq_RN_tensor {U U' W W' : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ W} {g : U' ⟶ W'}
    (hf : f.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual) (hfg : (f ⊗ₘ g).hom ∈ (EActY).actual) :
    HEq (RN (f ⊗ₘ g) hfg) (RecordDatum.otensor (RLaws) (RN f hf) (RN g hg)) :=
  (heq_of_eq (realNat_tensorHom Y N R' X E hK hO hf hg)).trans (RecordDatum.heq_ocast _ _ _)

set_option hygiene false in
local notation "BW" => blockWord Y b

open scoped Notation.B4

set_option hygiene false in
local notation "eB" => cellVacIdRec Y N R' X E hK hO b

/-- The cell word of `WT` is the wire letter `cw true`. -/
theorem cellWord_WT : cellWord Y N R' X E WT = [cw true] :=
  congrArg (List.map (cw)) (rword_wireListWord Y [true])

/-- The cell word of `WF` is the wire letter `cw false`. -/
theorem cellWord_WF : cellWord Y N R' X E WF = [cw false] :=
  congrArg (List.map (cw)) (rword_wireListWord Y [false])

/-- The cell word of the block word at `b` is `B4`. -/
theorem cellWord_BW (b : Bool) : cellWord Y N R' X E (blockWord Y b) = B4 :=
  congrArg (List.map (cw)) (blockWord_rword Y b)

/-- The dual of the wire letter `cw true` is `cw false`. -/
theorem wdual_cw_true : (X.fusedSys E.srt E.rs E.readerL).wdual (cw true) = cw false := rfl

set_option hygiene false in
macro "cw_eq" : tactic => `(tactic| (simp only [← cellWord_tensor, cellWord_WT, cellWord_WF, cellWord_BW,
  dual_cellWireLetter_true, dual_cellWireLetter_false, wdual_cw_true,
  List.cons_append, List.nil_append, List.append_assoc]; try rfl))

/-- The block maps `FB` are actual. -/
theorem FB_actual (b : Bool) : (FB b).hom ∈ (EActY).actual :=
  (congrArg (fun g => g.hom ∈ (EActY).actual) (Y.cellVacForm_eq b)).mpr (cellVacForm₀_actual Y b)

/-- The letter cap of the cell is actual. -/
theorem cellLetterCapC_actual : (cellLetterCapC Y).hom ∈ (EActY).actual :=
  (EActY).adjoint_mem (cellLetterCup_actual Y)

/-- The realized letter cap is the adjoint of the opened cup of `d`. -/
theorem heq_realNat_cellLetterCapC :
    HEq (RN (cellLetterCapC Y) (cellLetterCapC_actual Y))
      (RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw true))) :=
  (heq_of_eq (oadj_realNat Y N R' X E hK hO (cellLetterCup_actual Y) (cellLetterCapC_actual Y)).symm).trans
    (RecordDatum.heq_oadj rfl rfl (heq_realNat_cellLetterCup Y N R' X E hK hO))

set_option maxHeartbeats 2000000 in
/-- **The realization of the first bend of the passages**, in opened maps of the record words. -/
theorem heq_realNat_passMirrorL (b : Bool) (h : _) :
    HEq (RN (((AWY).adjoint (blockPassMap Y b true) ⊗ₘ 𝟙 (WF ⊗ BW)) ≫ (α_ BW WT (WF ⊗ BW)).hom ≫
        (𝟙 BW ⊗ₘ ((α_ WT WF BW).inv ≫ (cellLetterCapC Y ⊗ₘ 𝟙 BW) ≫ (λ_ BW).hom)) ≫ FB b) h)
      (RecordDatum.ocomp (RLaws) (v := (B4) ++ ([cw true, (Rn).dual (cw true)] ++ (B4)))
        (RecordDatum.ocomp (RLaws) (v := (B4) ++ (B4)) (RN (FB b) (FB_actual Y b))
          (RecordDatum.otensor (RLaws) eB (RecordDatum.ocomp (RLaws) eB
          (RecordDatum.otensor (RLaws) (RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw true))) eB))))
          (RecordDatum.otensor (RLaws) (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO b true))
            (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw false]) eB) :
            (Rn).OMap (([cw true] ++ (B4)) ++ ([cw false] ++ (B4)))
              (((B4) ++ [cw true]) ++ ([cw false] ++ (B4))))) := by
  have hP := blockPassMap_adjoint_actual Y b true
  have hI : ∀ U : Detectors.Alpha.AWords (LObjY), InducedCategory.Hom.hom (𝟙 U) ∈ (EActY).actual :=
    fun U => (EActY).id_mem _
  have hC := cellLetterCapC_actual Y
  have hFB := FB_actual Y b
  have hLm : (λ_ BW).hom.hom ∈ (EActY).actual := (EActY).leftUnitor_mem _
  have hCt : (cellLetterCapC Y ⊗ₘ 𝟙 BW).hom ∈ (EActY).actual := actual_tensorHom_cell Y hC (hI BW)
  have hK2 : ((cellLetterCapC Y ⊗ₘ 𝟙 BW) ≫ (λ_ BW).hom).hom ∈ (EActY).actual := (EActY).comp_mem hCt hLm
  have hKm : ((α_ WT WF BW).inv ≫ (cellLetterCapC Y ⊗ₘ 𝟙 BW) ≫ (λ_ BW).hom).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_assocInv (EActY) _ _ _) hK2
  have hT1 : (𝟙 BW ⊗ₘ ((α_ WT WF BW).inv ≫ (cellLetterCapC Y ⊗ₘ 𝟙 BW) ≫ (λ_ BW).hom)).hom ∈ (EActY).actual :=
    actual_tensorHom_cell Y (hI BW) hKm
  have hG2 : ((𝟙 BW ⊗ₘ ((α_ WT WF BW).inv ≫ (cellLetterCapC Y ⊗ₘ 𝟙 BW) ≫ (λ_ BW).hom)) ≫ FB b).hom ∈
      (EActY).actual := (EActY).comp_mem hT1 hFB
  have hG1 : ((α_ BW WT (WF ⊗ BW)).hom ≫ (𝟙 BW ⊗ₘ ((α_ WT WF BW).inv ≫ (cellLetterCapC Y ⊗ₘ 𝟙 BW) ≫
      (λ_ BW).hom)) ≫ FB b).hom ∈ (EActY).actual := (EActY).comp_mem ((EActY).associator_mem _ _ _) hG2
  have hT0 : ((AWY).adjoint (blockPassMap Y b true) ⊗ₘ 𝟙 (WF ⊗ BW)).hom ∈ (EActY).actual :=
    actual_tensorHom_cell Y hP (hI (WF ⊗ BW))
  have a0 := heq_RN_comp Y N R' X E hK hO hT0 hG1 h
  have a1 := heq_realNat_assocHom' Y N R' X E hK hO hG2 hG1
  have a2 := heq_RN_comp Y N R' X E hK hO hT1 hFB hG2
  have a3 := heq_RN_tensor Y N R' X E hK hO (hI BW) hKm hT1
  have a4 := heq_realNat_assocInv' Y N R' X E hK hO hK2 hKm
  have a5 := heq_RN_comp Y N R' X E hK hO hCt hLm hK2
  have a6 := heq_RN_tensor Y N R' X E hK hO hC (hI BW) hCt
  have a7 := heq_RN_tensor Y N R' X E hK hO hP (hI (WF ⊗ BW)) hT0
  have i1 := heq_realNat_id_tensor Y N R' X E hK hO WF BW
  have l1 := heq_realNat_leftUnitor Y N R' X E hK hO BW
  have c1 := heq_realNat_cellLetterCapC Y N R' X E hK hO
  have p1 := heq_realNat_adjPass Y N R' X E hK hO b true
  have w1 := heq_realNat_id_wire Y N R' X E hK hO false
  have cT : cellWord Y N R' X E WT = [cw true] := cellWord_WT Y N R' X E
  have cF : cellWord Y N R' X E WF = [cw false] := cellWord_WF Y N R' X E
  have cB : cellWord Y N R' X E BW = B4 := cellWord_BW Y N R' X E b
  have u1 : cellWord Y N R' X E (𝟙_ (Detectors.Alpha.AWords (LObjY))) = [] := rfl
  have tTB := (cellWord_tensor Y N R' X E WT BW).symm.trans (congrArg₂ (· ++ ·) cT cB)
  have tBT := (cellWord_tensor Y N R' X E BW WT).symm.trans (congrArg₂ (· ++ ·) cB cT)
  have tFB := (cellWord_tensor Y N R' X E WF BW).symm.trans (congrArg₂ (· ++ ·) cF cB)
  have tTF := (cellWord_tensor Y N R' X E WT WF).symm.trans (congrArg₂ (· ++ ·) cT cF)
  have t1B := (cellWord_tensor Y N R' X E (𝟙_ _) BW).symm.trans (congrArg₂ (· ++ ·) u1 cB)
  have tBB := (cellWord_tensor Y N R' X E BW BW).symm.trans (congrArg₂ (· ++ ·) cB cB)
  have tTFB := (cellWord_tensor Y N R' X E WT (WF ⊗ BW)).symm.trans (congrArg₂ (· ++ ·) cT tFB)
  have tTF_B := (cellWord_tensor Y N R' X E (WT ⊗ WF) BW).symm.trans (congrArg₂ (· ++ ·) tTF cB)
  have tB_TFB := (cellWord_tensor Y N R' X E BW (WT ⊗ (WF ⊗ BW))).symm.trans (congrArg₂ (· ++ ·) cB tTFB)
  have tTB_FB := (cellWord_tensor Y N R' X E (WT ⊗ BW) (WF ⊗ BW)).symm.trans (congrArg₂ (· ++ ·) tTB tFB)
  have tBT_FB := (cellWord_tensor Y N R' X E (BW ⊗ WT) (WF ⊗ BW)).symm.trans (congrArg₂ (· ++ ·) tBT tFB)
  refine a0.trans (RecordDatum.heq_ocomp_congr (RLaws) tTB_FB tBT_FB u1 (a1.trans (a2.trans ?_)) (a7.trans ?_))
  · refine RecordDatum.heq_ocomp_congr (RLaws) tB_TFB tBB u1 HEq.rfl (a3.trans ?_)
    refine RecordDatum.heq_otensor_congr (RLaws) cB cB tTFB cB HEq.rfl (a4.trans (a5.trans ?_))
    exact RecordDatum.heq_ocomp_congr (RLaws) tTF_B t1B cB l1 (a6.trans
      (RecordDatum.heq_otensor_congr (RLaws) tTF u1 cB cB c1 HEq.rfl))
  · exact RecordDatum.heq_otensor_congr (RLaws) tTB tBT tFB tFB p1 (i1.trans
      (RecordDatum.heq_otensor_congr (RLaws) cF cF cB cB w1 HEq.rfl))

set_option maxHeartbeats 2000000 in
/-- **The realization of the second bend of the passages**, in opened maps of the record words. -/
theorem heq_realNat_passMirrorR (b : Bool) (h : _) :
    HEq (RN ((𝟙 (WT ⊗ BW) ⊗ₘ (AWY).adjoint (blockPassMap Y b false)) ≫
        (α_ WT BW (BW ⊗ WF)).hom ≫
        (𝟙 WT ⊗ₘ ((α_ BW BW WF).inv ≫ (FB b ⊗ₘ 𝟙 WF) ≫ (λ_ WF).hom)) ≫ cellLetterCapC Y) h)
      (RecordDatum.ocomp (RLaws) (v := [cw true] ++ (((B4) ++ (B4)) ++ [(Rn).dual (cw true)]))
        (RecordDatum.ocomp (RLaws) (v := [cw true, (Rn).dual (cw true)])
          (RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw true)))
          (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true])
            (RecordDatum.ocomp (RLaws) (RecordDatum.oid (RLaws) [cw false])
              (RecordDatum.otensor (RLaws) (RN (FB b) (FB_actual Y b)) (RecordDatum.oid (RLaws) [cw false])))))
        (RecordDatum.otensor (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) eB)
            (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO b false)) :
          (Rn).OMap (([cw true] ++ (B4)) ++ ([cw false] ++ (B4))) (([cw true] ++ (B4)) ++ ((B4) ++ [cw false])))) := by
  have hP := blockPassMap_adjoint_actual Y b false
  have hI : ∀ U : Detectors.Alpha.AWords (LObjY), InducedCategory.Hom.hom (𝟙 U) ∈ (EActY).actual :=
    fun U => (EActY).id_mem _
  have hC := cellLetterCapC_actual Y
  have hFB := FB_actual Y b
  have hLm : (λ_ WF).hom.hom ∈ (EActY).actual := (EActY).leftUnitor_mem _
  have hFt : (FB b ⊗ₘ 𝟙 WF).hom ∈ (EActY).actual := actual_tensorHom_cell Y hFB (hI WF)
  have hK2 : ((FB b ⊗ₘ 𝟙 WF) ≫ (λ_ WF).hom).hom ∈ (EActY).actual := (EActY).comp_mem hFt hLm
  have hKm : ((α_ BW BW WF).inv ≫ (FB b ⊗ₘ 𝟙 WF) ≫ (λ_ WF).hom).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_assocInv (EActY) _ _ _) hK2
  have hT1 : (𝟙 WT ⊗ₘ ((α_ BW BW WF).inv ≫ (FB b ⊗ₘ 𝟙 WF) ≫ (λ_ WF).hom)).hom ∈ (EActY).actual :=
    actual_tensorHom_cell Y (hI WT) hKm
  have hG2 : ((𝟙 WT ⊗ₘ ((α_ BW BW WF).inv ≫ (FB b ⊗ₘ 𝟙 WF) ≫ (λ_ WF).hom)) ≫ cellLetterCapC Y).hom ∈
      (EActY).actual := (EActY).comp_mem hT1 hC
  have hG1 : ((α_ WT BW (BW ⊗ WF)).hom ≫ (𝟙 WT ⊗ₘ ((α_ BW BW WF).inv ≫ (FB b ⊗ₘ 𝟙 WF) ≫
      (λ_ WF).hom)) ≫ cellLetterCapC Y).hom ∈ (EActY).actual := (EActY).comp_mem ((EActY).associator_mem _ _ _) hG2
  have hT0 : (𝟙 (WT ⊗ BW) ⊗ₘ (AWY).adjoint (blockPassMap Y b false)).hom ∈ (EActY).actual :=
    actual_tensorHom_cell Y (hI (WT ⊗ BW)) hP
  have a0 := heq_RN_comp Y N R' X E hK hO hT0 hG1 h
  have a1 := heq_realNat_assocHom' Y N R' X E hK hO hG2 hG1
  have a2 := heq_RN_comp Y N R' X E hK hO hT1 hC hG2
  have a3 := heq_RN_tensor Y N R' X E hK hO (hI WT) hKm hT1
  have a4 := heq_realNat_assocInv' Y N R' X E hK hO hK2 hKm
  have a5 := heq_RN_comp Y N R' X E hK hO hFt hLm hK2
  have a6 := heq_RN_tensor Y N R' X E hK hO hFB (hI WF) hFt
  have a7 := heq_RN_tensor Y N R' X E hK hO (hI (WT ⊗ BW)) hP hT0
  have i1 := heq_realNat_id_tensor Y N R' X E hK hO WT BW
  have l1 := (heq_realNat_leftUnitor Y N R' X E hK hO WF).trans (heq_realNat_id_wire Y N R' X E hK hO false)
  have c1 := heq_realNat_cellLetterCapC Y N R' X E hK hO
  have p1 := heq_realNat_adjPass Y N R' X E hK hO b false
  have wT := heq_realNat_id_wire Y N R' X E hK hO true
  have wF := heq_realNat_id_wire Y N R' X E hK hO false
  have cT : cellWord Y N R' X E WT = [cw true] := cellWord_WT Y N R' X E
  have cF : cellWord Y N R' X E WF = [cw false] := cellWord_WF Y N R' X E
  have cB : cellWord Y N R' X E BW = B4 := cellWord_BW Y N R' X E b
  have u1 : cellWord Y N R' X E (𝟙_ (Detectors.Alpha.AWords (LObjY))) = [] := rfl
  have tTB := (cellWord_tensor Y N R' X E WT BW).symm.trans (congrArg₂ (· ++ ·) cT cB)
  have tBF := (cellWord_tensor Y N R' X E BW WF).symm.trans (congrArg₂ (· ++ ·) cB cF)
  have tFB := (cellWord_tensor Y N R' X E WF BW).symm.trans (congrArg₂ (· ++ ·) cF cB)
  have tTF := (cellWord_tensor Y N R' X E WT WF).symm.trans (congrArg₂ (· ++ ·) cT cF)
  have t1F := (cellWord_tensor Y N R' X E (𝟙_ _) WF).symm.trans (congrArg₂ (· ++ ·) u1 cF)
  have tBB := (cellWord_tensor Y N R' X E BW BW).symm.trans (congrArg₂ (· ++ ·) cB cB)
  have tBBF := (cellWord_tensor Y N R' X E BW (BW ⊗ WF)).symm.trans (congrArg₂ (· ++ ·) cB tBF)
  have tBB_F := (cellWord_tensor Y N R' X E (BW ⊗ BW) WF).symm.trans (congrArg₂ (· ++ ·) tBB cF)
  have tT_BBF := (cellWord_tensor Y N R' X E WT (BW ⊗ (BW ⊗ WF))).symm.trans (congrArg₂ (· ++ ·) cT tBBF)
  have tTB_FB := (cellWord_tensor Y N R' X E (WT ⊗ BW) (WF ⊗ BW)).symm.trans (congrArg₂ (· ++ ·) tTB tFB)
  have tTB_BF := (cellWord_tensor Y N R' X E (WT ⊗ BW) (BW ⊗ WF)).symm.trans (congrArg₂ (· ++ ·) tTB tBF)
  refine a0.trans (RecordDatum.heq_ocomp_congr (RLaws) tTB_FB tTB_BF u1 (a1.trans (a2.trans ?_)) (a7.trans ?_))
  · refine RecordDatum.heq_ocomp_congr (RLaws) tT_BBF tTF u1 c1 (a3.trans ?_)
    refine RecordDatum.heq_otensor_congr (RLaws) cT cT tBBF cF wT (a4.trans (a5.trans ?_))
    exact RecordDatum.heq_ocomp_congr (RLaws) tBB_F t1F cF l1 (a6.trans
      (RecordDatum.heq_otensor_congr (RLaws) tBB u1 cF cF HEq.rfl wF))
  · exact RecordDatum.heq_otensor_congr (RLaws) tTB tTB tFB tBF (i1.trans
      (RecordDatum.heq_otensor_congr (RLaws) cT cT cB cB wT HEq.rfl)) p1

set_option maxHeartbeats 2000000 in
/-- **The two realized bends of the passages agree** as opened maps of the record words (Lemmas 15.16 and 15.17): the
realization of `RNatCell.cellPassMirror_wordsC'`. -/
theorem cellPassMirror_opened (b : Bool) :
    (RecordDatum.ocomp (RLaws) (v := (B4) ++ ([cw true, (Rn).dual (cw true)] ++ (B4)))
        (RecordDatum.ocomp (RLaws) (v := (B4) ++ (B4)) (RN (FB b) (FB_actual Y b))
          (RecordDatum.otensor (RLaws) eB (RecordDatum.ocomp (RLaws) eB
          (RecordDatum.otensor (RLaws) (RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw true))) eB))))
          (RecordDatum.otensor (RLaws) (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO b true))
            (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw false]) eB) :
            (Rn).OMap (([cw true] ++ (B4)) ++ ([cw false] ++ (B4))) (((B4) ++ [cw true]) ++ ([cw false] ++ (B4))))) =
    (RecordDatum.ocomp (RLaws) (v := [cw true] ++ (((B4) ++ (B4)) ++ [(Rn).dual (cw true)]))
        (RecordDatum.ocomp (RLaws) (v := [cw true, (Rn).dual (cw true)])
          (RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw true)))
          (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true])
            (RecordDatum.ocomp (RLaws) (RecordDatum.oid (RLaws) [cw false])
              (RecordDatum.otensor (RLaws) (RN (FB b) (FB_actual Y b)) (RecordDatum.oid (RLaws) [cw false])))))
        (RecordDatum.otensor (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) eB)
            (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO b false)) :
          (Rn).OMap (([cw true] ++ (B4)) ++ ([cw false] ++ (B4))) (([cw true] ++ (B4)) ++ ((B4) ++ [cw false])))) := by
  have hI : ∀ U : Detectors.Alpha.AWords (LObjY), InducedCategory.Hom.hom (𝟙 U) ∈ (EActY).actual :=
    fun U => (EActY).id_mem _
  have hL : (((AWY).adjoint (blockPassMap Y b true) ⊗ₘ 𝟙 (WF ⊗ BW)) ≫ (α_ BW WT (WF ⊗ BW)).hom ≫
      (𝟙 BW ⊗ₘ ((α_ WT WF BW).inv ≫ (cellLetterCapC Y ⊗ₘ 𝟙 BW) ≫ (λ_ BW).hom)) ≫ FB b).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_tensorHom_cell Y (blockPassMap_adjoint_actual Y b true) (hI _))
      ((EActY).comp_mem ((EActY).associator_mem _ _ _) ((EActY).comp_mem (actual_tensorHom_cell Y (hI _)
        ((EActY).comp_mem (actual_assocInv (EActY) _ _ _) ((EActY).comp_mem
          (actual_tensorHom_cell Y (cellLetterCapC_actual Y) (hI _)) ((EActY).leftUnitor_mem _))))
        (FB_actual Y b)))
  have hR : ((𝟙 (WT ⊗ BW) ⊗ₘ (AWY).adjoint (blockPassMap Y b false)) ≫ (α_ WT BW (BW ⊗ WF)).hom ≫
      (𝟙 WT ⊗ₘ ((α_ BW BW WF).inv ≫ (FB b ⊗ₘ 𝟙 WF) ≫ (λ_ WF).hom)) ≫ cellLetterCapC Y).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_tensorHom_cell Y (hI _) (blockPassMap_adjoint_actual Y b false))
      ((EActY).comp_mem ((EActY).associator_mem _ _ _) ((EActY).comp_mem (actual_tensorHom_cell Y (hI _)
        ((EActY).comp_mem (actual_assocInv (EActY) _ _ _) ((EActY).comp_mem
          (actual_tensorHom_cell Y (FB_actual Y b) (hI _)) ((EActY).leftUnitor_mem _))))
        (cellLetterCapC_actual Y)))
  have e := realNat_of_eq Y N R' X E hK hO (cellPassMirror_wordsC' Y b) hL hR
  exact eq_of_heq ((heq_realNat_passMirrorL Y N R' X E hK hO b hL).symm.trans
    ((heq_of_eq e).trans (heq_realNat_passMirrorR Y N R' X E hK hO b hR)))

set_option hygiene false in
local notation "𝔻" => (⟨[cw true]⟩ : RecordDatum.WordCat (RLaws))

set_option hygiene false in
local notation "𝔼" => (⟨[(Rn).dual (cw true)]⟩ : RecordDatum.WordCat (RLaws))

set_option hygiene false in
local notation "𝔹" => (⟨[cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)]⟩ : RecordDatum.WordCat (RLaws))

open scoped Notation.PBn Notation.O₂n

/-- **The evaluation form of the mirror of the passages of a block at the record** (Lemmas 15.16 and 15.17): the bends
of the adjoints of the realized passages of the block `b` through `d` and `dᵛ` through the nested caps agree; with
`Structure.passMirror_mate` it gives the input `hpass` of the mirror of the turned block actions. -/
def CellPassMirrorEval (snake : (Rn).Snake) (b : Bool) : Prop :=
  ((RecordDatum.wordDagger (RLaws)).adjoint
      (RecordDatum.wordRd (RLaws) (cellBlockPass Y N R' X E hK hO b true) : 𝔹 ⊗ 𝔻 ⟶ 𝔻 ⊗ 𝔹) ▷ (𝔼 ⊗ 𝔹)) ≫
      (𝟙 ((𝔹 ⊗ 𝔻) ⊗ (𝔼 ⊗ 𝔹)) ⊗≫ 𝔹 ◁ ((O₂n).P.evaluation' ▷ 𝔹) ⊗≫ (PBn).P.evaluation') =
    ((𝔻 ⊗ 𝔹) ◁ (RecordDatum.wordDagger (RLaws)).adjoint
      (RecordDatum.wordRd (RLaws) (cellBlockPass Y N R' X E hK hO b false) : 𝔹 ⊗ 𝔼 ⟶ 𝔼 ⊗ 𝔹)) ≫
      (𝟙 ((𝔻 ⊗ 𝔹) ⊗ (𝔹 ⊗ 𝔼)) ⊗≫ 𝔻 ◁ ((PBn).P.evaluation' ▷ 𝔼) ⊗≫ (O₂n).P.evaluation')

end RNatCell

end SymPlGH.Evaluation.Odd.Record
