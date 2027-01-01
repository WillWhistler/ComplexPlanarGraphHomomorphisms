module


public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# Section 15.12, clause (T0) at the cell: the cable of a cut word through the letters of the wire

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its letters), Lemma 15.16.

For a word `U` over the alphabet of the cell with an actual projection `e` and actual passages `p_c` through the
letters `W`, `Wᵛ` (cut at their input), the passages cable to a map of words over the alphabet of the cell
(`RNatCell.cutCab`), an actual map (`cutCab_actual`), and the cable of the realized passages through the record word
of a list of letters of the wire is the realization of that cable (`letterCable_cutCab`). At the test of a side
(`U` the square of the probe, `e` the total-zero pair `P_DD`, `p_c` the cut power passage) this is the record strand
of the test through the words of the wire, the realization of the cell cable of the test (`letterCable_testCab`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.crWord

without_info_trees
open scoped Notation.RY

without_info_trees
open scoped Notation.cwW

without_info_trees
open scoped Notation.srcI

without_info_trees
open scoped Notation.tgtI

without_info_trees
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
  {U : Detectors.Alpha.AWords (LObjY)} (e : U ⟶ U) (he : e.hom ∈ (EActY).actual)
  (pc : ∀ b : Bool, U ⊗ wireLetterWord Y b ⟶ wireLetterWord Y b ⊗ U) (hpc : ∀ b, (pc b).hom ∈ (EActY).actual)

/-- **The cable of a cut word of the cell through a tree of letters**: through each letter the given passage, cabled
through the tree, with `ρ ≫ e ≫ λ⁻¹` through the unit. -/
def cutCab : ∀ x : WireTree, U ⊗ ((RY).evalTree x).obj ⟶ ((RY).evalTree x).obj ⊗ U :=
  WireTree.fullCable (Pw := cellWireWords Y) (cellWireLetter Y) U ((ρ_ U).hom ≫ e ≫ (λ_ U).inv) pc

include he hpc in
/-- The cable of the cut passages is actual. -/
theorem cutCab_actual : ∀ l, (cutCab Y e pc (WireTree.ofList l)).hom ∈ (EActY).actual
  | [] => (EActY).comp_mem ((EActY).rightUnitor_mem _)
      ((EActY).comp_mem (he) (ChainData.leftUnitor_inv_actual (act := EActY) _))
  | b :: l => (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _)
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ (hpc b))
        ((EActY).comp_mem ((EActY).associator_mem _ _ _)
          ((EActY).comp_mem ((EActY).whiskerLeft_mem _ (cutCab_actual l))
            (ChainData.associator_inv_actual (act := EActY) _ _ _))))

set_option maxHeartbeats 210000 in
include he hpc in
/-- **The cable through the empty list is the realized projection** along the identification with the empty word. -/
theorem letterCable_cutCab_nil
    (pass : ∀ c, (Rn).OMap (cellWord Y N R' X E U ++ [c]) ([c] ++ cellWord Y N R' X E U)) :
    RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass [] =
      realNatAt Y N R' X E hK hO (cutCab Y e pc (WireTree.ofList [])) (cutCab_actual Y e he pc hpc []) (jSrc Y N R'
          X E U (𝟙_ _))
        (jSrc Y N R' X E (𝟙_ _) U) := by
  have hC : (ρ_ U).inv ≫ cutCab Y e pc (WireTree.ofList []) = e ≫ (λ_ U).inv := Iso.inv_hom_id_assoc _ _
  have hm : (e ≫ (λ_ U).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem (he) (ChainData.leftUnitor_inv_actual (act := EActY) _)
  have hg' : ((ρ_ U).inv ≫ cutCab Y e pc (WireTree.ofList [])).hom ∈ (EActY).actual :=
    (congrArg (fun f : U ⟶ 𝟙_ _ ⊗ U => f.hom ∈ (EActY).actual) hC).mpr hm
  have r₀ := realNatAt_rightUnitor_inv Y N R' X E hK hO (cutCab_actual Y e he pc hpc []) hg' (jSrc Y N R' X E (𝟙_ _) U)
  have hl : (CTY) (λ_ U).inv = (CTY) (𝟙 U) :=
    (cellTransport_eq_cellTransportE Y (λ_ U).inv).trans ((congrArg (cellTransportE Y)
      ((Detectors.Alpha.Realized.realize_leftUnitor_inv (AlphY) U).trans
        (Detectors.Alpha.Realized.realize_id (AlphY) U).symm)).trans
      (cellTransport_eq_cellTransportE Y (𝟙 U)).symm)
  have hT : (CTY) ((ρ_ U).inv ≫ cutCab Y e pc (WireTree.ofList [])) = (CTY) e :=
    (congrArg (CTY) hC).trans ((cellTransport_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw e (λ_ U).inv).trans
      ((congrArg (· * (CTY) e) hl).trans ((cellTransport_comp Y.M Y.xfer Y.O (corner_one Y.O.res)
        (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw e (𝟙 U)).symm.trans
        (congrArg (CTY) (Category.comp_id e)))))
  have c1 : realNatAt Y N R' X E hK hO ((ρ_ U).inv ≫ cutCab Y e pc (WireTree.ofList [])) hg' (cellWordEquiv Y N
      R' X E U)
      (jSrc Y N R' X E (𝟙_ _) U) = realNat Y N R' X E hK hO e he :=
    RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO)
      rfl (jSrc_unit_left Y N R' X E U) hT (realNat_overL Y N R' X hO hg')
      (realNat_overL Y N R' X hO (he))
  have r := r₀.trans c1
  calc RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass [] =
        RecordDatum.ocast (Rn) (List.append_nil _).symm rfl (realNat Y N R' X E hK hO e he) := rfl
    _ = RecordDatum.ocast (Rn) (List.append_nil _).symm rfl (RecordDatum.ocast (Rn) (List.append_nil _) rfl
          (realNatAt Y N R' X E hK hO (cutCab Y e pc (WireTree.ofList [])) (cutCab_actual Y e he pc hpc []) (jSrc Y
              N R' X E U (𝟙_ _))
            (jSrc Y N R' X E (𝟙_ _) U))) :=
        congrArg (RecordDatum.ocast (Rn) (List.append_nil _).symm rfl) r.symm
    _ = _ := by rw [RecordDatum.ocast_ocast]; rfl

set_option maxHeartbeats 440000 in
include he hpc in
/-- **The cable through a letter followed by a list** is the realization of the cable of the cut passages, given the
cable through the list and the passage through the letter. -/
theorem letterCable_cutCab_cons
    (pass : ∀ c, (Rn).OMap (cellWord Y N R' X E U ++ [c]) ([c] ++ cellWord Y N R' X E U)) (b : Bool)
    (hpass : pass (cw b) = realNatAt Y N R' X E hK hO (pc b) (hpc b) (passSrcIdx Y N R' X E U b) (passTgtIdx Y N R' X E U b)) (l : List Bool)
    (ih : RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass (cellWord Y N R' X E (wireListWord Y l)) =
      realNatAt Y N R' X E hK hO (cutCab Y e pc (WireTree.ofList l)) (cutCab_actual Y e he pc hpc l) (jSrc Y N R' X
          E U (wireListWord Y l))
        (jSrc Y N R' X E (wireListWord Y l) U)) :
    RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass
        (cellWord Y N R' X E (wireListWord Y (b :: l))) =
      realNatAt Y N R' X E hK hO (cutCab Y e pc (WireTree.ofList (b :: l))) (cutCab_actual Y e he pc hpc (b :: l))
        (jSrc Y N R' X E U (wireListWord Y (b :: l))) (jSrc Y N R' X E (wireListWord Y (b :: l)) U) := by
  have hP := hpc b
  have hCl := cutCab_actual Y e he pc hpc l
  have h1W : InducedCategory.Hom.hom (𝟙 (wireListWord Y l)) ∈ (EActY).actual := (EActY).id_mem _
  have h1w : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have hPW : (pc b ▷ wireListWord Y l).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hP
  have hwC : (wireLetterWord Y b ◁ cutCab Y e pc (WireTree.ofList l)).hom ∈ (EActY).actual :=
      (EActY).whiskerLeft_mem _ hCl
  have hG₃ : ((wireLetterWord Y b ◁ cutCab Y e pc (WireTree.ofList l)) ≫
      (α_ (wireLetterWord Y b) (wireListWord Y l) U).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem hwC (ChainData.associator_inv_actual (act := EActY) _ _ _)
  have hG₂ : ((α_ (wireLetterWord Y b) U (wireListWord Y l)).hom ≫ (wireLetterWord Y b ◁ cutCab Y e pc
      (WireTree.ofList l)) ≫
      (α_ (wireLetterWord Y b) (wireListWord Y l) U).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).associator_mem _ _ _) hG₃
  have hG : ((pc b ▷ wireListWord Y l) ≫ (α_ (wireLetterWord Y b) U (wireListWord Y l)).hom ≫
      (wireLetterWord Y b ◁ cutCab Y e pc (WireTree.ofList l)) ≫ (α_ (wireLetterWord Y b) (wireListWord Y l)
          U).inv).hom ∈
        (EActY).actual := (EActY).comp_mem hPW hG₂
  have hG₃' : ((α_ (wireLetterWord Y b) U (wireListWord Y l)).inv ≫
      (α_ (wireLetterWord Y b) U (wireListWord Y l)).hom ≫ (wireLetterWord Y b ◁ cutCab Y e pc (WireTree.ofList l)) ≫
        (α_ (wireLetterWord Y b) (wireListWord Y l) U).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) hG₂
  -- the passage beside the list
  have e3 : realNatAt Y N R' X E hK hO (pc b ▷ wireListWord Y l) hPW
      ((RecordDatum.appendIdx (jSrc Y N R' X E U (wireLetterWord Y b))
        (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword U ++ (AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l))).symm)
      ((RecordDatum.appendIdx (jSrc Y N R' X E (wireLetterWord Y b) U)
        (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword U) ((AlphY).rword (wireListWord Y l))).symm) =
      RecordDatum.otensor (RLaws) (pass (cw b))
        (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireListWord Y l))) := by
    have t₁ := realNatAt_congr Y N R' X E hK hO (MonoidalCategory.tensorHom_id (pc b)
      (wireListWord Y l)).symm hPW (actual_tensorHom_cell Y hP h1W)
      ((RecordDatum.appendIdx (jSrc Y N R' X E U (wireLetterWord Y b))
        (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword U ++ (AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l))).symm)
      ((RecordDatum.appendIdx (jSrc Y N R' X E (wireLetterWord Y b) U)
        (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword U) ((AlphY).rword (wireListWord Y l))).symm)
    have t₂ := otensor_realNatAt_cast Y N R' X E hK hO hP h1W List.map_append.symm List.map_append.symm rfl rfl
      (appendIdx_cellWordEquiv Y N R' X E U (wireLetterWord Y b))
      (appendIdx_cellWordEquiv Y N R' X E (wireLetterWord Y b) U) (Equiv.ext fun _ => rfl)
      (Equiv.ext fun _ => rfl)
    have t₃ := congrArg₂ (RecordDatum.otensor (RLaws)) hpass.symm (realNat_id_wireList Y N R' X E hK hO l)
    exact t₁.trans (t₂.symm.trans t₃)
  -- the letter beside the cable through the list
  have e6 : realNatAt Y N R' X E hK hO (wireLetterWord Y b ◁ cutCab Y e pc (WireTree.ofList l)) hwC
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
        (jSrc Y N R' X E U (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword U ++ (AlphY).rword (wireListWord Y l))).symm)
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
        (jSrc Y N R' X E (wireListWord Y l) U)).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U)).symm) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireLetterWord Y b)))
        (RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass
          (cellWord Y N R' X E (wireListWord Y l))) := by
    have t₁ := realNatAt_congr Y N R' X E hK hO (MonoidalCategory.id_tensorHom (wireLetterWord Y b)
      (cutCab Y e pc (WireTree.ofList l))).symm hwC (actual_tensorHom_cell Y h1w hCl)
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
        (jSrc Y N R' X E U (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword U ++ (AlphY).rword (wireListWord Y l))).symm)
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
        (jSrc Y N R' X E (wireListWord Y l) U)).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U)).symm)
    have t₂ := otensor_realNatAt_cast Y N R' X E hK hO h1w hCl rfl rfl List.map_append.symm List.map_append.symm
      (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (appendIdx_cellWordEquiv Y N R' X E U (wireListWord Y l))
      (appendIdx_cellWordEquiv Y N R' X E (wireListWord Y l) U)
    have t₃ := congrArg₂ (RecordDatum.otensor (RLaws)) (realNat_id_wireLetter Y N R' X E hK hO b h1w) ih.symm
    exact t₁.trans (t₂.symm.trans t₃)
  -- the coordinates after the inverse associator
  have key := appendEquiv_assoc_coords (dim := (Rn).letterDim) (cellWordEquiv Y N R' X E (wireLetterWord Y b))
    (cellWordEquiv Y N R' X E (wireListWord Y l)) (cellWordEquiv Y N R' X E U)
    ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l)))
    ((WAY) ((AlphY).rword (wireListWord Y l)) ((AlphY).rword U))
    ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U))
    ((WAY) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword (wireListWord Y l)) ((AlphY).rword U))
  have hco : (jSrc Y N R' X E (wireLetterWord Y b ⊗ wireListWord Y l) U).trans
      (((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U)).trans
        (((Equiv.refl _).prodCongr ((WAY) ((AlphY).rword (wireListWord Y l)) ((AlphY).rword U))).trans
          ((Equiv.prodAssoc _ _ _).symm.trans
            ((((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l))).symm.prodCongr
              (Equiv.refl _)).trans ((WAY) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword (wireListWord Y l))
                ((AlphY).rword U)).symm)))).symm =
      (RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
        (jSrc Y N R' X E (wireListWord Y l) U)).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U)).symm := by
    have hY : (RecordDatum.appendIdx (jSrc Y N R' X E (wireLetterWord Y b) (wireListWord Y l))
        (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword (wireLetterWord Y b) ++
          (AlphY).rword (wireListWord Y l)) ((AlphY).rword U)).symm =
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
          (jSrc Y N R' X E (wireListWord Y l) U)).trans
          ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U)).symm).trans
        (((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U)).trans
          (((Equiv.refl _).prodCongr ((WAY) ((AlphY).rword (wireListWord Y l)) ((AlphY).rword U))).trans
            ((Equiv.prodAssoc _ _ _).symm.trans
              ((((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l))).symm.prodCongr
                (Equiv.refl _)).trans ((WAY) ((AlphY).rword (wireLetterWord Y b) ++
                  (AlphY).rword (wireListWord Y l)) ((AlphY).rword U)).symm)))) :=
      (key.trans (Equiv.ext fun _ => rfl : (Equiv.cast _).trans ((RecordDatum.appendIdx
        (jSrc Y N R' X E (wireLetterWord Y b) (wireListWord Y l)) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword (wireListWord Y l)) ((AlphY).rword U)).symm) =
        (RecordDatum.appendIdx (jSrc Y N R' X E (wireLetterWord Y b) (wireListWord Y l))
          (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword (wireLetterWord Y b) ++
            (AlphY).rword (wireListWord Y l)) ((AlphY).rword U)).symm)).symm
    have hJ : jSrc Y N R' X E (wireLetterWord Y b ⊗ wireListWord Y l) U =
        (RecordDatum.appendIdx (jSrc Y N R' X E (wireLetterWord Y b) (wireListWord Y l))
          (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword (wireLetterWord Y b) ++
            (AlphY).rword (wireListWord Y l)) ((AlphY).rword U)).symm :=
      congrArg (fun e' => (RecordDatum.appendIdx e' (cellWordEquiv Y N R' X E U)).trans ((WAY)
        ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword (wireListWord Y l)) ((AlphY).rword U)).symm)
        (jSrc_letter_left Y N R' X E b (wireListWord Y l)).symm
    exact (congrArg (fun e' => Equiv.trans e' _) hJ).trans ((congrArg (fun e' => Equiv.trans e' _) hY).trans
      ((Equiv.trans_assoc _ _ _).trans ((congrArg (Equiv.trans _) (Equiv.self_trans_symm _)).trans
        (Equiv.trans_refl _))))
  -- assemble
  have r1 := realNatAt_associator_inv Y N R' X E hK hO hG (cutCab_actual Y e he pc hpc (b :: l))
    (jSrc Y N R' X E (wireListWord Y (b :: l)) U)
  have r4₀ := realNatAt_associator_inv Y N R' X E hK hO hG₂ hG₃' (jSrc Y N R' X E (wireListWord Y (b :: l)) U)
  have r4₁ := realNatAt_congr Y N R' X E hK hO (Iso.inv_hom_id_assoc (α_ (wireLetterWord Y b) U (wireListWord Y l))
    ((wireLetterWord Y b ◁ cutCab Y e pc (WireTree.ofList l)) ≫ (α_ (wireLetterWord Y b) (wireListWord Y l) U).inv))
    hG₃' hG₃
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword (wireListWord Y l))).symm)).trans
      ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword U ++ (AlphY).rword (wireListWord Y l))).symm)
    (jSrc Y N R' X E (wireListWord Y (b :: l)) U)
  have r4₂ := realNatAt_comp_associator_inv Y N R' X E hK hO hwC hG₃
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword (wireListWord Y l))).symm)).trans
      ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword U ++ (AlphY).rword (wireListWord Y l))).symm)
    (jSrc Y N R' X E (wireListWord Y (b :: l)) U)
  have r4 := r4₂.symm.trans (r4₁.symm.trans r4₀)
  have hA : jSrc Y N R' X E U (wireLetterWord Y b ⊗ wireListWord Y l) =
      (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
        (jSrc Y N R' X E (wireLetterWord Y b) (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword (wireListWord Y l))).symm :=
    congrArg (fun e' => (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) e').trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword (wireListWord Y l))).symm)
      (jSrc_letter_left Y N R' X E b (wireListWord Y l)).symm
  have q1 := (congrArg (fun e' => realNatAt Y N R' X E hK hO (cutCab Y e pc (WireTree.ofList (b :: l)))
    (cutCab_actual Y e he pc hpc (b :: l)) e' (jSrc Y N R' X E (wireListWord Y (b :: l)) U)) hA).trans r1
  have q2 := ocomp_realNatAt Y N R' X E hK hO hPW hG₂
    ((RecordDatum.appendIdx (jSrc Y N R' X E U (wireLetterWord Y b))
      (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
      ((WAY) ((AlphY).rword U ++ (AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l))).symm)
    ((RecordDatum.appendIdx (jSrc Y N R' X E (wireLetterWord Y b) U)
      (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
      ((WAY) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword U) ((AlphY).rword (wireListWord Y l))).symm)
    (jSrc Y N R' X E (wireListWord Y (b :: l)) U)
  have q4 := (congrArg (RecordDatum.ocast (Rn) (List.append_assoc (cellWord Y N R' X E (wireLetterWord Y b))
    (cellWord Y N R' X E U) (cellWord Y N R' X E (wireListWord Y l))).symm rfl)
      (e6.symm.trans ((congrArg (realNatAt Y N R' X E hK hO (wireLetterWord Y b ◁ cutCab Y e pc (WireTree.ofList
          l)) hwC _)
        hco).symm.trans r4))).trans (RecordDatum.ocast_ocast _ _ _ _ _)
  have chain := (RecordDatum.ocomp_ocast_target_rfl (RLaws)
    (List.append_assoc (cellWord Y N R' X E (wireLetterWord Y b))
    (cellWord Y N R' X E U) (cellWord Y N R' X E (wireListWord Y l))) _ _).trans
    ((congrArg₂ (RecordDatum.ocomp (RLaws)) q4 e3.symm).trans q2)
  exact (congrArg (RecordDatum.ocast (Rn) (List.append_assoc (cellWord Y N R' X E U)
    (cellWord Y N R' X E (wireLetterWord Y b)) (cellWord Y N R' X E (wireListWord Y l))) rfl) chain).trans q1.symm

include he hpc in
/-- **The cable of the realized passages of the host through the letters of a list is the realization of the cable
of the cut passages** (Lemma 15.17), when the realized passages through the letters of the wire are the realized cut
passages. -/
theorem letterCable_cutCab
    (pass : ∀ c, (Rn).OMap (cellWord Y N R' X E U ++ [c]) ([c] ++ cellWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = realNatAt Y N R' X E hK hO (pc b) (hpc b) (passSrcIdx Y N R' X E U b) (passTgtIdx Y N R' X E U b)) :
    ∀ l : List Bool, RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass
        (cellWord Y N R' X E (wireListWord Y l)) =
      realNatAt Y N R' X E hK hO (cutCab Y e pc (WireTree.ofList l)) (cutCab_actual Y e he pc hpc l) (jSrc Y N R' X
          E U (wireListWord Y l))
        (jSrc Y N R' X E (wireListWord Y l) U)
  | [] => letterCable_cutCab_nil Y N R' X E hK hO e he pc hpc pass
  | b :: l => letterCable_cutCab_cons Y N R' X E hK hO e he pc hpc pass b (hpass b) l
      (letterCable_cutCab pass hpass l)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
