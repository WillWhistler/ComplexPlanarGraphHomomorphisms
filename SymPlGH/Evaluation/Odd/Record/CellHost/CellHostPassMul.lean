module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The realized passages of the host of the cell through the wire pass the product (Lemma 15.17)

Lemma 15.17 (the passages of a code through `W` and `Wᵛ` pass the product, passing the two
factors in turn), Section 15.

For a passage natural for a projection, the cable over two copies is natural for the tensor product of the projection
with itself (`pairPass_natural_tensor`), so a passage cut by the projection passes a product supported on it, the two
cut factors in turn (`cutLetterPass_mul`). Realized at the record with the identifications of the juxtaposed record
words, the passage of the realized host through a letter of the wire passes the realized product
(`cellHostWirePass_mul`), through the realization after the associator (`realNatAt_associator_hom`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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

/-! ### A cut passage passes a product -/

section CutPassMul

variable {Cc : Type*} [Category Cc] [MonoidalCategory Cc]
  {A Lt : Cc} {e : A ⟶ A} {mu : A ⊗ A ⟶ A} {p : A ⊗ Lt ⟶ Lt ⊗ A}

/-- **The cable of a passage over two copies is natural for a tensor product of maps the passage is natural for.** -/
theorem pairPass_natural_tensor (hn : (e ▷ Lt) ≫ p = p ≫ (Lt ◁ e)) :
    ((e ⊗ₘ e) ▷ Lt) ≫ pairPass p = pairPass p ≫ (Lt ◁ (e ⊗ₘ e)) := by
  unfold pairPass
  rw [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hn, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, hn, comp_whiskerRight_assoc, associator_naturality_middle_assoc]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- The cable of a passage cut by a projection over two copies, followed by a product supported on the projection. -/
theorem cutLetterPass_mul_core (hi : e ≫ e = e) (hn : (e ▷ Lt) ≫ p = p ≫ (Lt ◁ e))
    (hee : (e ⊗ₘ e) ≫ mu = mu) :
    (α_ A A Lt).hom ≫ (e ⊗ₘ ((e ▷ Lt) ≫ p)) ≫ (α_ A Lt A).inv ≫ (((e ▷ Lt) ≫ p) ⊗ₘ e) ≫ (α_ Lt A A).hom ≫
        (𝟙 Lt ⊗ₘ mu) = pairPass p ≫ (Lt ◁ mu) := by
  have hl : (A ◁ e) ≫ mu = mu := by
    rw [← hee, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hi]
  have hg : (e ▷ Lt) ≫ (e ▷ Lt) ≫ p = (e ▷ Lt) ≫ p := by
    rw [← Category.assoc, ← comp_whiskerRight, hi]
  rw [MonoidalCategory.tensorHom_def' e, MonoidalCategory.tensorHom_def _ e, id_tensorHom]
  simp only [Category.assoc]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hl,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hg, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← associator_naturality_middle_assoc, comp_whiskerRight, Category.assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, whisker_exchange, ← MonoidalCategory.tensorHom_def]
  have hnat := pairPass_natural_tensor (Lt := Lt) (p := p) hn
  unfold pairPass at hnat
  simp only [Category.assoc] at hnat
  rw [reassoc_of% hnat, ← MonoidalCategory.whiskerLeft_comp, hee]
  unfold pairPass
  simp only [Category.assoc]

/-- **A passage cut by a projection passes a product supported on the projection**, the two cut factors in turn. -/
theorem cutLetterPass_mul (hi : e ≫ e = e) (hn : (e ▷ Lt) ≫ p = p ≫ (Lt ◁ e))
    (hmu : (mu ▷ Lt) ≫ p = pairPass p ≫ (Lt ◁ mu)) (hme : mu ≫ e = mu) (hee : (e ⊗ₘ e) ≫ mu = mu) :
    (mu ⊗ₘ 𝟙 Lt) ≫ ((e ▷ Lt) ≫ p) = (α_ A A Lt).hom ≫ (e ⊗ₘ ((e ▷ Lt) ≫ p)) ≫ (α_ A Lt A).inv ≫
      (((e ▷ Lt) ≫ p) ⊗ₘ e) ≫ (α_ Lt A A).hom ≫ (𝟙 Lt ⊗ₘ mu) := by
  rw [cutLetterPass_mul_core hi hn hee, tensorHom_id, ← Category.assoc, ← comp_whiskerRight, hme, hmu]

end CutPassMul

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
open scoped Notation.cwW

without_info_trees
open scoped Notation.hW_2

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "cU" => cellWordEquiv Y N R' X E U

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "cWw" => cellWordEquiv Y N R' X E (wireLetterWord Y b)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "rU" => (AlphY).rword U

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "rWw" => (AlphY).rword (wireLetterWord Y b)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "AUU" => (RecordDatum.appendIdx (cU) (cU)).trans ((WAY) (rU) (rU)).symm

without_info_trees
open scoped Notation.srcI

without_info_trees
open scoped Notation.tgtI

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "exA" => (RecordDatum.appendIdx (AUU) (cWw)).trans ((WAY) (rU ++ rU) (rWw)).symm

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "exB" => (RecordDatum.appendIdx (cU) (srcI)).trans ((WAY) (rU) (rU ++ rWw)).symm

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "exC" => (RecordDatum.appendIdx (cU) (tgtI)).trans ((WAY) (rU) (rWw ++ rU)).symm

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "exD" => (RecordDatum.appendIdx (srcI) (cU)).trans ((WAY) (rU ++ rWw) (rU)).symm

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "exE" => (RecordDatum.appendIdx (tgtI) (cU)).trans ((WAY) (rWw ++ rU) (rU)).symm

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "exF" => (RecordDatum.appendIdx (cWw) (AUU)).trans ((WAY) (rWw) (rU ++ rU)).symm

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "O1" => RecordDatum.ocast (Rn) (List.append_assoc (hW) (hW) (cwW)).symm rfl

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "O2" => RecordDatum.ocast (Rn) (List.append_assoc (hW) (cwW) (hW)) rfl

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "O3" => RecordDatum.ocast (Rn) (List.append_assoc (cwW) (hW) (hW)).symm rfl

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PW" => cellHostWirePass Y N R' X E hK hO K Pp b

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "EK" => cellHostE Y N R' X E hK hO K

without_info_trees
open scoped Notation.aK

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


/-- **The realization of a map after the associator** is the realization of the map along the identification of the
juxtaposed record words, in the coordinates of the juxtaposed words. -/
theorem realNatAt_associator_hom {U V W Z : Detectors.Alpha.AWords (LObjY)} {G : U ⊗ (V ⊗ W) ⟶ Z}
    (hG : G.hom ∈ (EActY).actual) (hαG : ((α_ U V W).hom ≫ G).hom ∈ (EActY).actual) {z : List (Fin (Rn).letters)}
    (ez : WordIdx (Rn).letterDim z ≃ Fine.wordTy (YB) ((CBaseY) Z)) :
    realNatAt Y N R' X E hK hO ((α_ U V W).hom ≫ G) hαG
        ((RecordDatum.appendIdx ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
            (cellWordEquiv Y N R' X E V)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword V)).symm)
          (cellWordEquiv Y N R' X E W)).trans ((WAY) ((AlphY).rword U ++ (AlphY).rword V) ((AlphY).rword W)).symm)
        ez =
      RecordDatum.ocast (Rn) (List.append_assoc _ _ _).symm rfl (realNatAt Y N R' X E hK hO G hG
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
          ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E V) (cellWordEquiv Y N R' X E W)).trans
            ((WAY) ((AlphY).rword V) ((AlphY).rword W)).symm)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword V ++ (AlphY).rword W)).symm) ez) := by
  have hαα : ((α_ U V W).inv ≫ (α_ U V W).hom ≫ G).hom ∈ (EActY).actual :=
    (congrArg (fun f => InducedCategory.Hom.hom f ∈ (EActY).actual) (Iso.inv_hom_id_assoc (α_ U V W) G)).mpr hG
  have hA := realNatAt_associator_inv Y N R' X E hK hO hαG hαα ez
  have hB := realNatAt_congr Y N R' X E hK hO (Iso.inv_hom_id_assoc (α_ U V W) G) hαα hG
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E V) (cellWordEquiv Y N R' X E W)).trans
        ((WAY) ((AlphY).rword V) ((AlphY).rword W)).symm)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword V ++ (AlphY).rword W)).symm) ez
  exact (RecordDatum.ocast_ocast_symm (List.append_assoc _ _ _).symm rfl _).symm.trans
    (congrArg (RecordDatum.ocast (Rn) _ _) (hA.symm.trans hB))

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

include K in
/-- **The cut passage passes the unscaled product**, the two cut factors in turn. -/
theorem cellPassMap_mul (b : Bool) :
    (mu ⊗ₘ 𝟙 (wireLetterWord Y b)) ≫ cellPassMap Y Pp b =
      (α_ U U (wireLetterWord Y b)).hom ≫ (e ⊗ₘ cellPassMap Y Pp b) ≫ (α_ U (wireLetterWord Y b) U).inv ≫
        (cellPassMap Y Pp b ⊗ₘ e) ≫ (α_ (wireLetterWord Y b) U U).hom ≫ (𝟙 (wireLetterWord Y b) ⊗ₘ mu) :=
  InducedCategory.hom_ext (cutLetterPass_mul (congrArg InducedCategory.Hom.hom (CellWordCode.e_idem K))
    (Pp.natE b) (Pp.natMul b) (congrArg InducedCategory.Hom.hom (CellWordCode.mul_proj K))
    (congrArg InducedCategory.Hom.hom (CellWordCode.tensor_mul K)))

set_option maxHeartbeats 320000 in
/-- **The passage of the realized host through a letter of the wire passes the realized product**, the two factors in
turn, along the identifications of the juxtaposed record words. -/
theorem cellHostWirePass_mul (b : Bool) :
    RecordDatum.ocomp (RLaws) (cellHostWirePass Y N R' X E hK hO K Pp b)
        (RecordDatum.otensor (RLaws) (cellHostMul Y N R' X E hK hO K) (RecordDatum.oid (RLaws) (cwW))) =
      RecordDatum.ocast (Rn) (List.append_assoc (hW) (hW) (cwW)).symm rfl
        (RecordDatum.ocomp (RLaws)
          (RecordDatum.ocast (Rn) (List.append_assoc (hW) (cwW) (hW)) rfl
            (RecordDatum.ocomp (RLaws)
              (RecordDatum.ocast (Rn) (List.append_assoc (cwW) (hW) (hW)).symm rfl
                (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cwW)) (cellHostMul Y N R' X E hK hO K)))
              (RecordDatum.otensor (RLaws) (cellHostWirePass Y N R' X E hK hO K Pp b)
                (cellHostE Y N R' X E hK hO K))))
          (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (cellHostWirePass Y N R' X E hK hO K Pp b))) := by
  have h1 : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have hg := cellPassMap_actual Y K Pp b
  have hmu := CellWordCode.hmu K
  have he := CellWordCode.he K
  have hM1 := actual_tensorHom_cell Y hmu h1
  have hEg := actual_tensorHom_cell Y he hg
  have hgE := actual_tensorHom_cell Y hg he
  have h1M := actual_tensorHom_cell Y h1 hmu
  have hα3 : ((α_ (wireLetterWord Y b) U U).hom ≫ (𝟙 (wireLetterWord Y b) ⊗ₘ mu)).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).associator_mem _ _ _) h1M
  have hS := (EActY).comp_mem hgE hα3
  have hα2 : ((α_ U (wireLetterWord Y b) U).inv ≫ (cellPassMap Y Pp b ⊗ₘ e) ≫ (α_ (wireLetterWord Y b) U U).hom ≫
      (𝟙 (wireLetterWord Y b) ⊗ₘ mu)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) hS
  have hT := (EActY).comp_mem hEg hα2
  have hα1 : ((α_ U U (wireLetterWord Y b)).hom ≫ (e ⊗ₘ cellPassMap Y Pp b) ≫ (α_ U (wireLetterWord Y b) U).inv ≫
      (cellPassMap Y Pp b ⊗ₘ e) ≫ (α_ (wireLetterWord Y b) U U).hom ≫ (𝟙 (wireLetterWord Y b) ⊗ₘ mu)).hom ∈
      (EActY).actual :=
    (EActY).comp_mem ((EActY).associator_mem _ _ _) hT
  have hId := realNat_id_wireLetter Y N R' X E hK hO b h1
  have L1 := otensor_realNatAt_cast Y N R' X E hK hO hmu h1 List.map_append.symm rfl rfl rfl
    (appendIdx_cellWordEquiv Y N R' X E U U) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
    (Equiv.ext fun _ => rfl)
  have L2 := ocomp_realNatAt Y N R' X E hK hO hM1 hg (exA) (srcI) (tgtI)
  have L3 := realNatAt_congr Y N R' X E hK hO (cellPassMap_mul Y K Pp b) ((EActY).comp_mem hM1 hg) hα1 (exA)
    (tgtI)
  have L4 := realNatAt_associator_hom Y N R' X E hK hO hT hα1 (tgtI)
  have L6 := otensor_cellHostE_realNatAt Y N R' X E hK hO K hg List.map_append.symm List.map_append.symm
    (appendIdx_cellWordEquiv Y N R' X E U (wireLetterWord Y b))
    (appendIdx_cellWordEquiv Y N R' X E (wireLetterWord Y b) U)
  have L5 := (ocomp_realNatAt Y N R' X E hK hO hEg hα2 (exB) (exC) (tgtI)).symm
  have L7 := realNatAt_associator_inv Y N R' X E hK hO hS hα2 (tgtI)
  have L9 := otensor_realNatAt_cast Y N R' X E hK hO hg he List.map_append.symm List.map_append.symm rfl rfl
    (appendIdx_cellWordEquiv Y N R' X E U (wireLetterWord Y b))
    (appendIdx_cellWordEquiv Y N R' X E (wireLetterWord Y b) U) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  have L8 := (ocomp_realNatAt Y N R' X E hK hO hgE hα3 (exD) (exE) (tgtI)).symm
  have L10 := realNatAt_associator_hom Y N R' X E hK hO h1M hα3 (tgtI)
  have L11 := otensor_realNatAt_cast Y N R' X E hK hO h1 hmu rfl rfl List.map_append.symm rfl
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (appendIdx_cellWordEquiv Y N R' X E U U)
    (Equiv.ext fun _ => rfl)
  have eA : RecordDatum.otensor (RLaws) (cellHostMul Y N R' X E hK hO K) (RecordDatum.oid (RLaws) (cwW)) =
      X.ι K.a_field.choose • realNatAt Y N R' X E hK hO (mu ⊗ₘ 𝟙 (wireLetterWord Y b)) hM1 (exA) (srcI) :=
    (otensor_smul_left (laws := RLaws) _ _ _).trans (congrArg (X.ι K.a_field.choose • ·)
      ((congrArg (RecordDatum.otensor (RLaws) (realNatAt Y N R' X E hK hO mu hmu (AUU) (cU))) hId.symm).trans L1))
  have eR : RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cwW)) (cellHostMul Y N R' X E hK hO K) =
      X.ι K.a_field.choose • realNatAt Y N R' X E hK hO (𝟙 (wireLetterWord Y b) ⊗ₘ mu) h1M (exF) (tgtI) :=
    (otensor_smul_right (laws := RLaws) _ _ _).trans (congrArg (X.ι K.a_field.choose • ·)
      ((congrArg (fun A => RecordDatum.otensor (RLaws) A (realNatAt Y N R' X E hK hO mu hmu (AUU) (cU)))
        hId.symm).trans L11))
  refine (congrArg (RecordDatum.ocomp (RLaws) (cellHostWirePass Y N R' X E hK hO K Pp b)) eA).trans ?_
  refine ((ocomp_smul_right (laws := RLaws) _ _ _).trans (congrArg (X.ι K.a_field.choose • ·)
    (L2.trans (L3.trans (L4.trans (congrArg (RecordDatum.ocast (Rn) _ rfl) (L5.trans
      (congrArg (fun Z => RecordDatum.ocomp (RLaws) Z _) (L7.trans (congrArg (RecordDatum.ocast (Rn) _ rfl)
        (L8.trans (congrArg (fun Z => RecordDatum.ocomp (RLaws) Z _) L10)))))))))))).trans ?_
  refine Eq.symm ((congrArg (fun T => O1 (RecordDatum.ocomp (RLaws) (O2 (RecordDatum.ocomp (RLaws) (O3 T)
    (RecordDatum.otensor (RLaws) (PW) (EK)))) (RecordDatum.otensor (RLaws) (EK) (PW)))) eR).trans ?_)
  refine (congrArg₂ (fun P Q => O1 (RecordDatum.ocomp (RLaws) (O2 (RecordDatum.ocomp (RLaws)
    (O3 (aK • realNatAt Y N R' X E hK hO (𝟙 (wireLetterWord Y b) ⊗ₘ mu) h1M (exF) (tgtI))) P)) Q)) L9 L6).trans ?_
  refine (congrArg (fun Z => O1 (RecordDatum.ocomp (RLaws) (O2 (RecordDatum.ocomp (RLaws) Z
    (realNatAt Y N R' X E hK hO _ hgE (exD) (exE)))) (realNatAt Y N R' X E hK hO _ hEg (exB) (exC))))
    (ocast_smul _ _ _ _)).trans ?_
  refine (congrArg (fun Z => O1 (RecordDatum.ocomp (RLaws) (O2 Z)
    (realNatAt Y N R' X E hK hO _ hEg (exB) (exC)))) (ocomp_smul_left (laws := RLaws) _ _ _)).trans ?_
  refine (congrArg (fun Z => O1 (RecordDatum.ocomp (RLaws) Z (realNatAt Y N R' X E hK hO _ hEg (exB) (exC))))
    (ocast_smul _ _ _ _)).trans ?_
  exact (congrArg (fun Z => O1 Z) (ocomp_smul_left (laws := RLaws) _ _ _)).trans (ocast_smul _ _ _ _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
