module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeWord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# B2 at the products of the probes and the slot conjugates of the unit of the grade code (Section 15)

Lemmas 15.16 and 15.17 (the grades: the twisted product of the codes of the two probes), Lemma 15.17.

* `cellGradeHost_unit_eq`: the unit of the grade code is the product of the normalized cups `η m^*` of the two probes;
* `conjLift_probeMul`: B2 at the product of each probe (anchors `η ⊗ η → η`);
* `gradeUnit₀_eq`, `conjNat_gradeUnit₀`, `gradeRetr_back`: the unscaled unit of the grade code is a multiple of
  the product of the cups of the two probes; it carries its slot conjugates and has an actual map back.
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
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

section Grade

open scoped RNatCell.Notation.At
set_option hygiene false in
local notation "GCupC" => cellGradeCup M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))



/-- **The unit of the grade code is the product of the normalized cups `η m^*` of the two probes** (Lemma 15.17). -/
theorem cellGradeHost_unit_eq :
    (cellGradeHost M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz).unit =
      (𝟙 _ ≫ (λ_ _).inv) ≫ ((((Real.sqrt ((At) true).r : ℝ) : ℂ)⁻¹ • (GCupC) true) ⊗ₘ
        (((Real.sqrt ((At) false).r : ℝ) : ℂ)⁻¹ • (GCupC) false)) :=
  rfl

end Grade

section GenericGram

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] {d : MonoidalDagger 𝒞}

/-- The Gram of `u m^*` for a coisometry `m` is the Gram of `u`. -/
theorem cup_gram_of_special {A B : 𝒞} {u : 𝟙_ 𝒞 ⟶ A} {m : B ⟶ A} (special : d.adjoint m ≫ m = 𝟙 A) {c : ℂ}
    (hu : u ≫ d.adjoint u = c • 𝟙 _) : (u ≫ d.adjoint m) ≫ d.adjoint (u ≫ d.adjoint m) = c • 𝟙 _ := by
  rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc (d.adjoint m), special, Category.id_comp,
    hu]

end GenericGram

namespace RNatCell

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.EWY Notation.JCY_2 Notation.TEY Notation.RY Notation.crLetterY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y Notation.Mul₀Y Notation.AtY
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

























variable {Y}

/-! ### The products of the probes -/

variable (Y) in
/-- The multiplication of a probe is actual. -/
theorem probeMul_actual (b : Bool) : ((ExtCY).side b).probe.mul ∈ (EActY).actual :=
  cellProbeMul_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b

variable (Y) in
/-- The unit of a probe is actual. -/
theorem probeUnit_actual (b : Bool) : ((ExtCY).side b).probe.unit ∈ (EActY).actual :=
  cellProbeUnit_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b

variable (Y) in
/-- The Gram of the unit of a probe is the vacuum support of the side times the identity. -/
theorem probeUnit_gram (b : Bool) :
    ((ExtCY).side b).probe.unit ≫ (EDagY).adjoint ((ExtCY).side b).probe.unit = (cellVacSupport Y.M b : ℂ) • 𝟙 _ :=
  cellProbeUnit_gram Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b

/-- The vacuum support of the cell is nonzero. -/
theorem vacSupport_ne (b : Bool) : (cellVacSupport Y.M b : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (cellVacSupport_pos Y.M b).ne'

/-- The product of the probe of side `b` as a map of words of its letter. -/
abbrev probeLetterMul (b : Bool) :
    (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl b)) :
      Detectors.Alpha.AWords (LObjY)) ⟶ FreeMonoidalCategory.of (Sum.inr (Sum.inl b)) :=
  InducedCategory.homMk ((ExtCY).side b).probe.mul

set_option maxHeartbeats 290000 in
/-- **B2 at the product of each probe** (Section 15): the anchors `η ⊗ η → η`. -/
theorem conjLift_probeMul (b : Bool) : ConjLiftForm (Y := Y) (Y.realizeWire (probeLetterMul (Y := Y) b)) := by
  have hl : (λ_ _).inv ≫ (probeLetterUnit (Y := Y) b ⊗ₘ 𝟙 _) ≫ probeLetterMul (Y := Y) b = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_id]
    exact InducedCategory.hom_ext ((ExtCY).side b).probe.unit_mul
  have hback : probeLetterUnit (Y := Y) b ≫ (AWY).adjoint (probeLetterUnit (Y := Y) b) =
      (cellVacSupport Y.M b : ℂ) • 𝟙 _ :=
    InducedCategory.hom_ext (probeUnit_gram Y b)
  exact conjLift_of_conjAnchor Y (realizeWire_act' (probeMul_actual Y b))
    (Y.realizeWire ((λ_ _).inv ≫ (probeLetterUnit (Y := Y) b ⊗ₘ probeLetterUnit (Y := Y) b)))
    (Y.realizeWire (probeLetterUnit (Y := Y) b))
    ((realizeWire_comp Y _ _).symm.trans (congrArg Y.realizeWire (unit_mul_anchor (Category.comp_id _) hl)))
    (conjAnc_of_retract ((cutState_probeUnit b).tensor (cutState_probeUnit b)).conj_nat (cutState_probeUnit b).conj_nat
      (realizeWire_act' (g := (AWY).adjoint (probeLetterUnit (Y := Y) b))
        ((EActY).adjoint_mem (probeUnit_actual Y b))) (vacSupport_ne b) (realizeWire_back hback))

/-- The realized probe multiplication has slot conjugates carried by natural maps. -/
theorem conjNatE_probeMul (b : Bool) : ConjNatE ((AlphY).realize (probeLetterMul (Y := Y) b).hom) :=
  ConjNatE.of_wire (ConjNat.of_conjLift (realizeWire_act' (probeMul_actual Y b)) (conjLift_probeMul b))

/-! ### The unit of the grade code -/

/-- The cup `η m^*` of the probe of side `b` as a state of the square of its letter. -/
abbrev gradeCupL (b : Bool) : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶
    (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl b)) :
      Detectors.Alpha.AWords (LObjY)) :=
  probeLetterUnit (Y := Y) b ≫ (AWY).adjoint (probeLetterMul (Y := Y) b)

/-- The cup of the grade code is actual. -/
theorem gradeCup_actual (b : Bool) : (gradeCupL (Y := Y) b).hom ∈ (EActY).actual :=
  (EActY).comp_mem (probeUnit_actual Y b) ((EActY).adjoint_mem (probeMul_actual Y b))

/-- The Gram of the cup of a probe is the vacuum support of the side times the identity. -/
theorem probeCup_gram (b : Bool) :
    (((ExtCY).side b).probe.unit ≫ (EDagY).adjoint ((ExtCY).side b).probe.mul) ≫
      (EDagY).adjoint (((ExtCY).side b).probe.unit ≫ (EDagY).adjoint ((ExtCY).side b).probe.mul) =
    (cellVacSupport Y.M b : ℂ) • 𝟙 _ :=
  cup_gram_of_special ((ExtCY).side b).probe.special (probeUnit_gram Y b)

/-- The Gram of the cup of the grade code is the vacuum support of the side times the identity. -/
theorem gradeCup_gram (b : Bool) : (gradeCupL (Y := Y) b).hom ≫ (EDagY).adjoint (gradeCupL (Y := Y) b).hom =
    (cellVacSupport Y.M b : ℂ) • 𝟙 _ :=
  probeCup_gram b

/-- The realized grade cup has slot conjugates carried by natural maps. -/
theorem conjNatE_gradeCup (b : Bool) : ConjNatE ((AlphY).realize (gradeCupL (Y := Y) b).hom) := by
  have e : (AlphY).realize (gradeCupL (Y := Y) b).hom = (AlphY).realize (probeLetterUnit (Y := Y) b).hom ≫
      (EDagY).adjoint ((AlphY).realize (probeLetterMul (Y := Y) b).hom) :=
    (Detectors.Alpha.Realized.realize_comp (AlphY) (probeLetterUnit (Y := Y) b).hom
      ((AWY).adjoint (probeLetterMul (Y := Y) b)).hom).trans
      (congrArg _ (Detectors.Alpha.Realized.realize_adjoint (AlphY) (probeLetterMul (Y := Y) b).hom).symm)
  rw [e]
  exact (cutState_probeUnit b).conj_nat_e.comp (conjNatE_probeMul b).adjoint

variable (Y) in
/-- The scale of the unscaled unit of the grade code against the product of the cups of the two probes. -/
abbrev gradeK : ℂ := Y.gradeScale * ((Real.sqrt ((AtY) true).r : ℝ) : ℂ)⁻¹ * ((Real.sqrt ((AtY) false).r : ℝ) : ℂ)⁻¹

/-- The grade constant is nonzero. -/
theorem gradeK_ne : gradeK Y ≠ 0 :=
  mul_ne_zero (mul_ne_zero Y.gradeScale_ne (inv_ne_zero (left_ne_zero_of_mul Y.gradeScale_ne)))
    (inv_ne_zero (right_ne_zero_of_mul Y.gradeScale_ne))

variable (Y) in
/-- **The unscaled unit of the grade code is a multiple of the product of the cups of the two probes**
(Lemma 15.17). -/
theorem gradeUnit₀_eq : Y.gradeUnit₀.hom =
    gradeK Y • ((λ_ (𝟙_ _)).inv ≫ ((gradeCupL (Y := Y) true).hom ⊗ₘ (gradeCupL (Y := Y) false).hom)) :=
  Y.gradeUnit₀_hom.trans ((congrArg (Y.gradeScale • ·) (cellGradeHost_unit_eq Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
    Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem
    Y.gradeVe_pos)).trans (smul_unitor_tensor_smul _ _ _ _ _))

/-- **The unscaled unit of the grade code carries its slot conjugates.** -/
theorem conjNat_gradeUnit₀ : ConjNat Y (Y.realizeWire Y.gradeUnit₀) := by
  have e : (AlphY).realize Y.gradeUnit₀.hom = gradeK Y • ((λ_ (𝟙_ _)).inv ≫
      ((AlphY).realize (gradeCupL (Y := Y) true).hom ⊗ₘ (AlphY).realize (gradeCupL (Y := Y) false).hom) ≫
        ((ExtCY).appendIso _ _).inv) :=
    (congrArg (AlphY).realize (gradeUnit₀_eq Y)).trans ((realize_smul_alpha (AlphY) _ _).trans
      (congrArg (gradeK Y • ·) (realize_tensor_states (AlphY) _ _)))
  change ConjNat Y (wireOf (Y := Y) ((AlphY).realize Y.gradeUnit₀.hom))
  rw [e]
  exact (((conjNatE_gradeCup true).tensor_states (conjNatE_gradeCup false)).smul _).wire

/-- The map back from the word of the grade code: the adjoints of the two cups. -/
abbrev gradeRetr : Y.gradeWord ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)) :=
  ((AWY).adjoint (gradeCupL (Y := Y) true) ⊗ₘ (AWY).adjoint (gradeCupL (Y := Y) false)) ≫ (λ_ _).hom

/-- The grade retraction is actual. -/
theorem gradeRetr_actual : (gradeRetr (Y := Y)).hom ∈ (EActY).actual :=
  (EActY).comp_mem (actual_tensorHom_mem (EActY) ((EActY).adjoint_mem (gradeCup_actual true))
    ((EActY).adjoint_mem (gradeCup_actual false))) ((EActY).leftUnitor_mem _)

/-- **The unscaled unit of the grade code followed by the map back is a nonzero multiple of the identity.** -/
theorem gradeRetr_back : Y.gradeUnit₀.hom ≫ (gradeRetr (Y := Y)).hom =
    (gradeK Y * ((cellVacSupport Y.M true : ℂ) * (cellVacSupport Y.M false : ℂ))) • 𝟙 _ :=
  (congrArg (· ≫ (gradeRetr (Y := Y)).hom) (gradeUnit₀_eq Y)).trans ((Linear.smul_comp _ _ _ _ _ _).trans
    ((congrArg (gradeK Y • ·) (tensor_states_back₂ (gradeCup_gram true) (gradeCup_gram false))).trans
      (smul_smul _ _ _)))

/-- The scalar of the grade retraction is nonzero. -/
theorem gradeRetr_ne : gradeK Y * ((cellVacSupport Y.M true : ℂ) * (cellVacSupport Y.M false : ℂ)) ≠ 0 :=
  mul_ne_zero gradeK_ne (mul_ne_zero (vacSupport_ne true) (vacSupport_ne false))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
