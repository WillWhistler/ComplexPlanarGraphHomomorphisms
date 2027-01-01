module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCopyCutsOf
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCrossReal
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostRangeCut
public import SymPlGH.Evaluation.Odd.Record.CrossCutReadingsBend
public import SymPlGH.Evaluation.Odd.Record.CrossCutReadingsCoupons
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCrossLawsWire
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutCross
public import SymPlGH.Evaluation.Odd.Record.WordPassScalars
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The vacuum of the realized uncut host at the bent datum and the centrality of the copies (Lemma 15.17)

Lemmas 15.16 and 15.17.

The crossing of the realized uncut host with itself at the base pair is the realization of the self-passage of the
range vacuum of the host (`wholeHost_cross₀_eq`, `cellBent_hostSelf`), so it satisfies the crossing laws of a vacuum
cut by the realized projection (`CellHostCrossReal`); read in the category of opened words they make the readings of
the realized host a vacuum on the range of its projection (`RNatCell.wholeHostRangePassage`, through
`RecordDatum.rangePassageOfReadings`). Hence a copy of the centre on the host projection, fixed by the separability
projection (`centreCopy_osepW_bend`) and passed by the crossing as the unit is, is central for the realized product
(`RNatCell.wholeHost_centreCopy_central`, `CopyCutData.c_central`).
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
open SymPlGH.Evaluation.Symmetric (sepMorW)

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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Rb_3
  Notation.lawsb_3 Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY
  Notation.HostY Notation.Mul₀Y_3 Notation.Unit₀Y_3 Notation.HRY Notation.AWdY Notation.Aq Notation.AA Notation.AWd
  Notation.WH_UH_etc Notation.saH Notation.sbH

variable {Pi : Detectors.Alpha.aread (AlphY).obj (UH) ⟶ Detectors.Alpha.aread (AlphY).obj (UH)}
  (Pp : LetterPasses (AlphY) (UH) (HRY).e.hom Pi (Mul₀Y).hom (Unit₀Y).hom) (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.CentresOneY Notation.ZW_cZ Notation.SXH_eH Notation.mH_2

set_option hygiene false in
local notation "uH" => (cellHostUnit Y N R' X E hK hO (WH))

set_option hygiene false in
local notation "X₀" => (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL)

open scoped Notation.hS'a

/-! ### The cut induced self-crossing of the host is the self-passage of its range vacuum -/

set_option hygiene false in
local notation "AHw" => (RecordDatum.ocast (Rn) (List.append_assoc (cellHostWord Y N R' X E (UH))
  (cellHostWord Y N R' X E (UH)) (cellHostWord Y N R' X E (UH))).symm rfl
  (RecordDatum.otensor (RLaws) (eH) (RecordDatum.otensor (RLaws) (eH) (eH))))

set_option hygiene false in
local notation "AIw" => (RecordDatum.ocast (Rn) (List.append_assoc (cellHostWord Y N R' X E (UH))
  (cellHostWord Y N R' X E (UH)) (cellHostWord Y N R' X E (UH))) rfl
  (RecordDatum.otensor (RLaws) (RecordDatum.otensor (RLaws) (eH) (eH)) (eH)))

/-! ### The crossing laws of the realized uncut host, read at the bent datum -/

/-- The crossing of the realized uncut host is supported on the realized projections, as opened maps. -/
theorem wholeHost_cross_supp_omap (hSself : hostSelfCab Y Pp = (HRY).self) :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (eH) (eH))
      (RecordDatum.ocomp (RLaws) (X₀) (RecordDatum.otensor (RLaws) (eH) (eH))) = X₀ :=
  cellHostCross_supp Y N R' X E hK hO (WH) (hS'a) (wholeHost_cross₀_eq Y N R' X E hK hO Pp UL)
    (rangePassage_cutSelf_supp Y (e := (HRY).e) (HRY).toRangePassage rfl hSself)

set_option maxHeartbeats 480000

/-- The opened naturality of the crossing of the realized uncut host for its product. -/
theorem wholeHost_cross_mul_omap (hSself : hostSelfCab Y Pp = (HRY).self) :
    RecordDatum.ocomp (RLaws) (X₀) (RecordDatum.otensor (RLaws) (mH) (eH)) =
      RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (eH) (mH)) (RecordDatum.ocomp (RLaws) (AHw)
        (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (X₀) (eH)) (RecordDatum.ocomp (RLaws) (AIw)
          (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (eH) (X₀)) (AHw))))) := by
  have h0 := cellHostCross_mul₀ Y N R' X E hK hO (WH) (hS'a)
    (wholeHost_cross₀_eq Y N R' X E hK hO Pp UL)
    (rangePassage_cutSelf_mul Y (K := WH) (HRY).toRangePassage rfl (hostRange_mul_eq Y) hSself)
  have k1 : RecordDatum.ocomp (RLaws) (X₀) (RecordDatum.otensor (RLaws) (mH) (eH)) =
      X.ι (WH).a_field.choose • RecordDatum.ocomp (RLaws) (X₀) (RecordDatum.otensor (RLaws)
        (realNatAt Y N R' X E hK hO _ (CellWordCode.hmu (WH)) (AH) (cellWordEquiv Y N R' X E (UH))) (eH)) :=
    (congrArg (RecordDatum.ocomp (RLaws) (X₀)) (otensor_smul_left (laws := RLaws) _ _ _)).trans
      (ocomp_smul_right (laws := RLaws) _ _ _)
  have k2 := (congrArg (fun t => RecordDatum.ocomp (RLaws) t (RecordDatum.ocomp (RLaws) (AHw)
      (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (X₀) (eH)) (RecordDatum.ocomp (RLaws) (AIw)
        (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (eH) (X₀)) (AHw))))))
    (otensor_smul_right (laws := RLaws) (X.ι (WH).a_field.choose) (eH)
      (realNatAt Y N R' X E hK hO _ (CellWordCode.hmu (WH)) (AH) (cellWordEquiv Y N R' X E (UH))))).trans
    (ocomp_smul_left (laws := RLaws) _ _ _)
  exact k1.trans ((congrArg (X.ι (WH).a_field.choose • ·) h0).trans k2.symm)


set_option maxHeartbeats 200000

/-- The word reading of the crossing of the whole host is supported on the vacuum. -/
theorem wholeHost_wordRd_cross_supp (hSself : hostSelfCab Y Pp = (HRY).self) (hNe : CellNatural Y N R' X E (HRY).e)
    (hXb : (Rb).OBimod (lawsb) (X₀)) :
    (RecordDatum.wordRd (lawsb) (eH) ⊗ₘ RecordDatum.wordRd (lawsb) (eH)) ≫ RecordDatum.wordRd (lawsb) (X₀) ≫
      (RecordDatum.wordRd (lawsb) (eH) ⊗ₘ RecordDatum.wordRd (lawsb) (eH)) = RecordDatum.wordRd (lawsb) (X₀) := by
  have hE := (obimod_cellHostE Y N R' X E hK hO (WH) hNe)
  have hXa := RecordDatum.obimod_of_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon hXb
  have h : RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (eH) (eH))
      (RecordDatum.ocomp (RLaws) (X₀) (RecordDatum.otensor (RLaws) (eH) (eH))) = X₀ :=
    cellHostCross_supp Y N R' X E hK hO (WH) (hS'a)
      (wholeHost_cross₀_eq Y N R' X E hK hO Pp UL)
      (rangePassage_cutSelf_supp Y (e := (HRY).e) (HRY).toRangePassage rfl hSself)
  exact RecordDatum.wordRd_cross_supp_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut
    (Rb).coupon hE hXa h

/-- The word reading of the crossing of the whole host is unitary. -/
theorem wholeHost_wordRd_cross_unitary (hSself : hostSelfCab Y Pp = (HRY).self)
    (hNe : CellNatural Y N R' X E (HRY).e) (hXb : (Rb).OBimod (lawsb) (X₀)) :
    RecordDatum.wordRd (lawsb) (X₀) ≫ (RecordDatum.wordDagger (lawsb)).adjoint (RecordDatum.wordRd (lawsb) (X₀)) =
      RecordDatum.wordRd (lawsb) (eH) ⊗ₘ RecordDatum.wordRd (lawsb) (eH) := by
  have hE := (obimod_cellHostE Y N R' X E hK hO (WH) hNe)
  have hXa := RecordDatum.obimod_of_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon hXb
  have h : RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (X₀)) (X₀) =
      RecordDatum.otensor (RLaws) (eH) (eH) :=
    cellHostCross_unitary Y N R' X E hK hO (WH) (hS'a)
      (wholeHost_cross₀_eq Y N R' X E hK hO Pp UL)
      (rangePassage_cutSelf_unitary Y (e := (HRY).e) (HRY).toRangePassage rfl hSself)
  exact RecordDatum.wordRd_cross_unitary_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut
    (Rb).coupon hE hXa h

/-- The word reading of the crossing of the whole host is involutive. -/
theorem wholeHost_wordRd_cross_inv (hSself : hostSelfCab Y Pp = (HRY).self)
    (hNe : CellNatural Y N R' X E (HRY).e) (hXb : (Rb).OBimod (lawsb) (X₀)) :
    RecordDatum.wordRd (lawsb) (X₀) ≫ RecordDatum.wordRd (lawsb) (X₀) =
      RecordDatum.wordRd (lawsb) (eH) ⊗ₘ RecordDatum.wordRd (lawsb) (eH) := by
  have hE := (obimod_cellHostE Y N R' X E hK hO (WH) hNe)
  have hXa := RecordDatum.obimod_of_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon hXb
  have h : RecordDatum.ocomp (RLaws) (X₀) (X₀) = RecordDatum.otensor (RLaws) (eH) (eH) :=
    cellHostCross_inv Y N R' X E hK hO (WH) (hS'a)
      (wholeHost_cross₀_eq Y N R' X E hK hO Pp UL)
      (rangePassage_cutSelf_inv Y (e := (HRY).e) (HRY).toRangePassage rfl hSself)
  exact RecordDatum.wordRd_cross_inv_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut
    (Rb).coupon hE hXa h

/-- The word reading of the crossing of the whole host passes the unit. -/
theorem wholeHost_wordRd_cross_unit (hSself : hostSelfCab Y Pp = (HRY).self)
    (hNe : CellNatural Y N R' X E (HRY).e) (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hXb : (Rb).OBimod (lawsb) (X₀)) :
    (RecordDatum.wordRd (lawsb) (uH) ▷ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb))) ≫
        RecordDatum.wordRd (lawsb) (X₀) =
      (λ_ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb))).hom ≫ RecordDatum.wordRd (lawsb) (eH) ≫
        (ρ_ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ◁ RecordDatum.wordRd (lawsb) (uH)) := by
  have hE := (obimod_cellHostE Y N R' X E hK hO (WH) hNe)
  have hXa := RecordDatum.obimod_of_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon hXb
  have hU := (obimod_cellHostUnit Y N R' X E hK hO (WH) hNu)
  have h0 := cellHostCross_unit₀ Y N R' X E hK hO (WH) (hS'a)
    (wholeHost_cross₀_eq Y N R' X E hK hO Pp UL)
    (rangePassage_cutSelf_unit Y (K := WH) (HRY).toRangePassage rfl (hostRange_unit_eq Y) hSself)
  have h : RecordDatum.ocomp (RLaws) (X₀) (RecordDatum.otensor (RLaws) (uH) (eH)) =
      RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn) (List.append_nil _) rfl
        (RecordDatum.otensor (RLaws) (eH) (uH))) (eH) := by
    have k1 : RecordDatum.ocomp (RLaws) (X₀) (RecordDatum.otensor (RLaws) (uH) (eH)) =
        X.ι (WH).b_field.choose • RecordDatum.ocomp (RLaws) (X₀)
          (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO _ (CellWordCode.hu (WH))) (eH)) :=
      (congrArg (RecordDatum.ocomp (RLaws) (X₀)) (otensor_smul_left (laws := RLaws) _ _ _)).trans
        (ocomp_smul_right (laws := RLaws) _ _ _)
    have k2 : RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn) (List.append_nil _) rfl
        (RecordDatum.otensor (RLaws) (eH) (uH))) (eH) =
        X.ι (WH).b_field.choose • RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn) (List.append_nil _) rfl
          (RecordDatum.otensor (RLaws) (eH) (realNat Y N R' X E hK hO _ (CellWordCode.hu (WH))))) (eH) :=
      (congrArg (fun t => RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn)
        (List.append_nil (cellHostWord Y N R' X E (UH))) rfl t) (eH)) (otensor_smul_right (laws := RLaws) _ _ _)).trans
        ((congrArg (fun t => RecordDatum.ocomp (RLaws) t (eH)) (ocast_smul _ _ _ _)).trans
          (ocomp_smul_left (laws := RLaws) _ _ _))
    exact k1.trans ((congrArg (X.ι (WH).b_field.choose • ·) h0).trans k2.symm)
  have hs := wholeHost_cross_supp_omap Y N R' X E hK hO Pp UL hSself
  exact RecordDatum.wordRd_cross_unit_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut
    (Rb).coupon hE hU hXa
    (cellHostE_idem Y N R' X E hK hO (WH)) hs h

/-- The word reading of the crossing of the whole host passes the multiplication. -/
theorem wholeHost_wordRd_cross_mul (hSself : hostSelfCab Y Pp = (HRY).self)
    (hNe : CellNatural Y N R' X E (HRY).e) (hNm : CellNatural Y N R' X E (Mul₀Y))
    (hXb : (Rb).OBimod (lawsb) (X₀)) :
    (RecordDatum.wordRd (lawsb) (mH) ▷ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb))) ≫
        RecordDatum.wordRd (lawsb) (X₀) =
      (α_ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ⟨cellHostWord Y N R' X E (UH)⟩
          ⟨cellHostWord Y N R' X E (UH)⟩).hom ≫
        ((⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ◁ RecordDatum.wordRd (lawsb) (X₀)) ≫
        (α_ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ⟨cellHostWord Y N R' X E (UH)⟩
          ⟨cellHostWord Y N R' X E (UH)⟩).inv ≫
        (RecordDatum.wordRd (lawsb) (X₀) ▷ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb))) ≫
        (α_ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ⟨cellHostWord Y N R' X E (UH)⟩
          ⟨cellHostWord Y N R' X E (UH)⟩).hom ≫
        ((⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ◁ RecordDatum.wordRd (lawsb) (mH)) := by
  have hE := (obimod_cellHostE Y N R' X E hK hO (WH) hNe)
  have hXa := RecordDatum.obimod_of_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon hXb
  have hM := (obimod_cellHostMul Y N R' X E hK hO (WH) hNm)
  have h := wholeHost_cross_mul_omap Y N R' X E hK hO Pp UL hSself
  have hs := wholeHost_cross_supp_omap Y N R' X E hK hO Pp UL hSself
  exact RecordDatum.wordRd_cross_mul_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut
    (Rb).coupon hE hM hXa
    (cellHostE_idem Y N R' X E hK hO (WH))
    (cellHostMul_tensorE Y N R' X E hK hO (WH)) hs h

/-- The word reading of the crossing of the whole host satisfies the braid relation. -/
theorem wholeHost_wordRd_cross_braid (hSself : hostSelfCab Y Pp = (HRY).self)
    (hNe : CellNatural Y N R' X E (HRY).e) (hXb : (Rb).OBimod (lawsb) (X₀)) :
    (RecordDatum.wordRd (lawsb) (X₀) ▷ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb))) ≫
        ((α_ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ⟨cellHostWord Y N R' X E (UH)⟩
          ⟨cellHostWord Y N R' X E (UH)⟩).hom ≫
        ((⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ◁ RecordDatum.wordRd (lawsb) (X₀)) ≫
        (α_ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ⟨cellHostWord Y N R' X E (UH)⟩
          ⟨cellHostWord Y N R' X E (UH)⟩).inv ≫
        (RecordDatum.wordRd (lawsb) (X₀) ▷ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb))) ≫
        (α_ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ⟨cellHostWord Y N R' X E (UH)⟩
          ⟨cellHostWord Y N R' X E (UH)⟩).hom) =
      ((α_ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ⟨cellHostWord Y N R' X E (UH)⟩
          ⟨cellHostWord Y N R' X E (UH)⟩).hom ≫
        ((⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ◁ RecordDatum.wordRd (lawsb) (X₀)) ≫
        (α_ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ⟨cellHostWord Y N R' X E (UH)⟩
          ⟨cellHostWord Y N R' X E (UH)⟩).inv ≫
        (RecordDatum.wordRd (lawsb) (X₀) ▷ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb))) ≫
        (α_ (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ⟨cellHostWord Y N R' X E (UH)⟩
          ⟨cellHostWord Y N R' X E (UH)⟩).hom) ≫
        ((⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ◁ RecordDatum.wordRd (lawsb) (X₀)) := by
  have hE := (obimod_cellHostE Y N R' X E hK hO (WH) hNe)
  have hXa := RecordDatum.obimod_of_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon hXb
  have h := cellHostCross_braid Y N R' X E hK hO (WH) (hS'a)
    (wholeHost_cross₀_eq Y N R' X E hK hO Pp UL)
    (rangePassage_cutSelf_braid Y (e := (HRY).e) (HRY).toRangePassage rfl hSself)
  have hs := wholeHost_cross_supp_omap Y N R' X E hK hO Pp UL hSself
  exact RecordDatum.wordRd_cross_braid_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut
    (Rb).coupon hE hXa
    (cellHostE_idem Y N R' X E hK hO (WH)) hs h

/-! ### The vacuum of the readings and the centrality of the copies -/

/-- **The readings of the realized uncut host at the bent datum form a vacuum on the range of its projection**
(Lemma 15.17): the projection, product and unit of the realized host with its crossing at the base pair. -/
def wholeHostRangePassage (hSself : hostSelfCab Y Pp = (HRY).self) (hNe : CellNatural Y N R' X E (HRY).e)
    (hNm : CellNatural Y N R' X E (Mul₀Y)) (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hXb : (Rb).OBimod (lawsb) (X₀)) :
    Structure.RangePassage (RecordDatum.wordDagger (lawsb))
      (⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) :=
  RecordDatum.rangePassageOfReadings (lawsb) (wholeHost_openedHostLaws_bend Y N R' X E hK hO hNe hNm hNu)
    (wholeHost_wordRd_cross_supp Y N R' X E hK hO Pp UL hSself hNe hXb)
    (wholeHost_wordRd_cross_unitary Y N R' X E hK hO Pp UL hSself hNe hXb)
    (wholeHost_wordRd_cross_inv Y N R' X E hK hO Pp UL hSself hNe hXb)
    (wholeHost_wordRd_cross_mul Y N R' X E hK hO Pp UL hSself hNe hNm hXb)
    (wholeHost_wordRd_cross_unit Y N R' X E hK hO Pp UL hSself hNe hNu hXb)
    (wholeHost_wordRd_cross_braid Y N R' X E hK hO Pp UL hSself hNe hXb)

/-- The copies of the centre lie on the projection of the realized uncut host. -/
theorem wholeHost_centreCopy_e {zs : N.τ} {hZ : N.G.code zs = (ZW).codeR} (hF : CentreCopyField Y N R' (ZW) zs hZ X)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) : RecordDatum.ocomp (RLaws) (eH) ((cZ) i) = (cZ) i := by
  have a := centreCopy_e_of Y N R' (ZW) zs hZ X E hK hO hF (cellBlockRoot Y X) i (CellWordCode.he (WH))
    ((congrArg (_ ≫ ·) (wholeHostCode_e Y)).trans (Category.comp_id _))
  exact a

set_option maxHeartbeats 1100000

/-- **The copies of the centre are central for the realized product of the uncut host** (`CopyCutData.c_central`,
Lemma 15.17): bimodule copies on the projection of the host, passed by its crossing as the unit is. -/
theorem wholeHost_centreCopy_central {zs : N.τ} {hZ : N.G.code zs = (ZW).codeR}
    (hF : CentreCopyField Y N R' (ZW) zs hZ X) (hSself : hostSelfCab Y Pp = (HRY).self)
    (hNe : CellNatural Y N R' X E (HRY).e) (hNm : CellNatural Y N R' X E (Mul₀Y))
    (hNu : CellNatural Y N R' X E (Unit₀Y)) (hXb : (Rb).OBimod (lawsb) (X₀))
    (hc : ∀ i, (Rn).OBimod (RLaws) ((cZ) i))
    (hcross : ∀ i, RecordDatum.ocomp (lawsb) (X₀)
      (RecordDatum.otensor (lawsb) ((cZ) i) (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E (UH)))) =
      RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb) (List.append_nil _) rfl
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E (UH))) ((cZ) i))) (eH))
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    RecordDatum.ocomp (lawsb) (mH)
      (RecordDatum.ocast (Rb) (List.append_nil _) rfl
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E (UH))) ((cZ) i))) =
      RecordDatum.copyCutO (lawsb) (mH) ((cZ) i) := by
  have hL := wholeHost_openedHostLaws_bend Y N R' X E hK hO hNe hNm hNu
  have hce : RecordDatum.ocomp (lawsb) (eH) ((cZ) i) = (cZ) i := wholeHost_centreCopy_e Y N R' X E hK hO hF i
  exact RecordDatum.central_of_osepW (wholeHostRangePassage Y N R' X E hK hO Pp UL hSself hNe hNm hNu hXb) rfl rfl
    rfl rfl hL.obimod_e hL.obimod_mul hL.obimod_unit hXb (hc i) hce
    (centreCopy_osepW_bend Y N R' X E hK hO Pp UL hF hSself hNe hNm hNu hXb i) (hcross i)

/-! ### The copies pass the crossing; their supports cut the letters -/

set_option maxHeartbeats 200000

open scoped Notation.sZ

/-- The letters of the record word of a word over the alphabet of the cell are wire letters. -/
theorem cellWord_wireLetter {V : Detectors.Alpha.AWords (LObjY)} (a : Fin (Rn).letters)
    (ha : a ∈ cellWord Y N R' X E V) : CellWireLetters N R' X E a := by
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

set_option maxHeartbeats 900000

/-- **The copies of the centre pass the crossing of the realized uncut host with itself** (`CopyCutData.c_cross`):
the host word consists of wire letters, whose passages the copies pass. -/
theorem wholeHost_centreCopy_cross {zs : N.τ} {hZ : N.G.code zs = (ZW).codeR}
    (hF : CentreCopyField Y N R' (ZW) zs hZ X) (hNe : CellNatural Y N R' X E (HRY).e)
    (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y Pp b)) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
    (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
    (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j) (hc : ∀ i, (Rn).OBimod (RLaws) ((cZ) i))
    (hpassW : ∀ c, CellWireLetters N R' X E c → ∀ i, RecordDatum.ocomp (lawsb)
      (cellWirePass₀ Y N R' X E hK hO (WH) Pp UL c)
        (RecordDatum.otensor (lawsb) ((cZ) i) (RecordDatum.oid (lawsb) [c])) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) ((cZ) i))
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    RecordDatum.ocomp (lawsb) (X₀)
      (RecordDatum.otensor (lawsb) ((cZ) i) (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E (UH)))) =
      RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb) (List.append_nil _) rfl
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E (UH))) ((cZ) i))) (eH) :=
  RecordDatum.cross_of_pass (obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO (WH) hNe))
    (cellHostE_idem Y N R' X E hK hO (WH)) (obimod_cellWirePass₀ Y N R' X E hK hO (WH) Pp UL hN hper h₁ h₂ hUL)
    (hc i) (wholeHost_centreCopy_e Y N R' X E hK hO hF i)
    (fun a ha => hpassW a (cellWord_wireLetter Y N R' X E a ha) i)

set_option maxHeartbeats 200000

/-- **The supports of the copies of the centre are central** at the uncut host. -/
theorem wholeHost_centreSupp_central {zs : N.τ} {hZ : N.G.code zs = (ZW).codeR}
    (hF : CentreCopyField Y N R' (ZW) zs hZ X) (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hc : ∀ i, (Rn).OBimod (RLaws) ((cZ) i)) (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    (Rb).IsCentral ((sZ) i) :=
  (Rn).isCentral_smul _ (centreSupp_central (E := E) (hK := hK) (hO := hO) (hF := hF) (root := cellBlockRoot Y X)
    (i := i) (b := hostDB Y) (hc := hc i) (hU := obimod_cellHostUnit Y N R' X E hK hO (ZW) hNu))

/-- **The copies of the centre against the realized unit of the uncut host** (`CopyCutData.c_norm`): `u^* c = d_B s`
on the empty word. -/
theorem wholeHost_centreCopy_norm {zs : N.τ} {hZ : N.G.code zs = (ZW).codeR}
    (hF : CentreCopyField Y N R' (ZW) zs hZ X) (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hc : ∀ i, (Rn).OBimod (RLaws) ((cZ) i)) (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    RecordDatum.ocomp (lawsb) (RecordDatum.oadj (lawsb) (uH)) ((cZ) i) =
      (hostDB Y : X.L.K) • RecordDatum.ocut (Rb) ((sZ) i) (RecordDatum.oid (lawsb) []) := by
  have hb : (hostDB Y : X.L.K) ≠ 0 := fun h0 => (Nat.cast_ne_zero (R := ℂ)).mpr (CentresOneY).dB_pos.ne'
    ((map_natCast X.L.complexEmbedding _).symm.trans ((congrArg _ h0).trans (map_zero _)))
  have hs0 : (Rn).IsCentral (centreSupp E hK hO hF (cellBlockRoot Y X) i (hostDB Y)) :=
    centreSupp_central (E := E) (hK := hK) (hO := hO) (hF := hF) (root := cellBlockRoot Y X) (i := i)
      (b := hostDB Y) (hc := hc i) (hU := obimod_cellHostUnit Y N R' X E hK hO (ZW) hNu)
  have a := centreCopy_c_norm_host (E := E) (hK := hK) (hO := hO) (K' := WH) (hF := hF)
    (root := cellBlockRoot Y X) (i := i) (hb := hb) (hs := hs0)
  exact a

/-- The supports of the copies of the centre cut a wire letter as they cut its right side. -/
theorem wholeHost_centreSupp_letter_wire {zs : N.τ} {hZ : N.G.code zs = (ZW).codeR}
    (hF : CentreCopyField Y N R' (ZW) zs hZ X) (hNe : CellNatural Y N R' X E (HRY).e)
    (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y Pp b)) (hc : ∀ i, (Rn).OBimod (RLaws) ((cZ) i))
    (hpassW : ∀ c, CellWireLetters N R' X E c → ∀ i, RecordDatum.ocomp (lawsb)
      (cellWirePass₀ Y N R' X E hK hO (WH) Pp UL c)
        (RecordDatum.otensor (lawsb) ((cZ) i) (RecordDatum.oid (lawsb) [c])) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) ((cZ) i))
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (a : Fin (Rn).letters)
    (ha : CellWireLetters N R' X E a) :
    RecordDatum.ocut (Rb) ((sZ) i) (RecordDatum.oid (lawsb) [a]) =
      RecordDatum.rcut (lawsb) ((sZ) i) (RecordDatum.oid (lawsb) [a]) := by
  have hb : (hostDB Y : X.L.K) ≠ 0 := fun h0 => (Nat.cast_ne_zero (R := ℂ)).mpr (CentresOneY).dB_pos.ne'
    ((map_natCast X.L.complexEmbedding _).symm.trans ((congrArg _ h0).trans (map_zero _)))
  have hs := wholeHost_centreSupp_central Y N R' X E hK hO hF hNu hc i
  have hnorm := wholeHost_centreCopy_norm Y N R' X E hK hO hF hNu hc i
  have he := obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO (WH) hNe)
  have hu := obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO (WH) hNu)
  have hcb := obimod_bendDatum N R' X E (hc i)
  have hceb := (RecordDatum.ocomp_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon _ _).trans
    (wholeHost_centreCopy_e Y N R' X E hK hO hF i)
  have hL := cellWirePass₀_openedPassLaws Y N R' X E hK hO (WH) Pp UL hN a ha
  have k := RecordDatum.sletter_of_pass he hu hL.obimod hcb hceb hL.unitary hL.unit (hpassW a ha i) hs hb hnorm
  exact k

/-- The supports of the copies of the centre cut a letter that is not a wire letter as they cut its right side. -/
theorem wholeHost_centreSupp_letter_fused {zs : N.τ} {hZ : N.G.code zs = (ZW).codeR}
    (hF : CentreCopyField Y N R' (ZW) zs hZ X) (hNe : CellNatural Y N R' X E (HRY).e)
    (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y Pp b)) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
    (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
    (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
    (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
    (hc : ∀ i, (Rn).OBimod (RLaws) ((cZ) i))
    (hpassW : ∀ c, CellWireLetters N R' X E c → ∀ i, RecordDatum.ocomp (lawsb)
      (cellWirePass₀ Y N R' X E hK hO (WH) Pp UL c)
        (RecordDatum.otensor (lawsb) ((cZ) i) (RecordDatum.oid (lawsb) [c])) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) ((cZ) i))
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (a : Fin (Rn).letters)
    (ha : ¬ CellWireLetters N R' X E a) :
    RecordDatum.ocut (Rb) ((sZ) i) (RecordDatum.oid (lawsb) [a]) =
      RecordDatum.rcut (lawsb) ((sZ) i) (RecordDatum.oid (lawsb) [a]) := by
  have hs := wholeHost_centreSupp_central Y N R' X E hK hO hF hNu hc i
  have kf := cellWirePass₀_fused Y N R' X E hK hO (WH) Pp UL hper h₁ h₂ hU hUL a ha
  obtain ⟨x, y, φ, hx, hy, hφ, hφi, -, -, -⟩ := kf
  have kx := wholeHost_centreSupp_letter_wire Y N R' X E hK hO Pp UL hF hNe hNu hN hc hpassW i x hx
  have ky := wholeHost_centreSupp_letter_wire Y N R' X E hK hO Pp UL hF hNe hNu hN hc hpassW i y hy
  have kxy := RecordDatum.cut_oid_append hs kx ky
  have k := RecordDatum.cut_oid_of_isometry hs hφ hφi kxy
  exact k

/-- **The supports of the copies of the centre cut every letter as they cut its right side**
(`CopyCutData.s_letter`, Lemma 15.17): a wire letter by its passage, which passes the unit and the copy, every other
letter through its unitary reading on two wire letters. -/
theorem wholeHost_centreSupp_letter {zs : N.τ} {hZ : N.G.code zs = (ZW).codeR}
    (hF : CentreCopyField Y N R' (ZW) zs hZ X) (hNe : CellNatural Y N R' X E (HRY).e)
    (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y Pp b)) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
    (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
    (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
    (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
    (hc : ∀ i, (Rn).OBimod (RLaws) ((cZ) i))
    (hpassW : ∀ c, CellWireLetters N R' X E c → ∀ i, RecordDatum.ocomp (lawsb)
      (cellWirePass₀ Y N R' X E hK hO (WH) Pp UL c)
        (RecordDatum.otensor (lawsb) ((cZ) i) (RecordDatum.oid (lawsb) [c])) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) ((cZ) i))
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (a : Fin (Rn).letters) :
    RecordDatum.ocut (Rb) ((sZ) i) (RecordDatum.oid (lawsb) [a]) =
      RecordDatum.rcut (lawsb) ((sZ) i) (RecordDatum.oid (lawsb) [a]) := by
  by_cases ha : CellWireLetters N R' X E a
  · exact wholeHost_centreSupp_letter_wire Y N R' X E hK hO Pp UL hF hNe hNu hN hc hpassW i a ha
  · exact wholeHost_centreSupp_letter_fused Y N R' X E hK hO Pp UL hF hNe hNu hN hper h₁ h₂ hU hUL hc hpassW i a ha

end RNatCell

end SymPlGH.Evaluation.Odd.Record
