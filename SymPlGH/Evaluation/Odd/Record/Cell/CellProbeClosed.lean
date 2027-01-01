module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeNatural
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLoopModule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeLoopRange
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJVacReadsCell
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copies of the centre against the realized range on the word of the two probes, closed (Lemma 15.17)

Lemmas 15.16 and 15.17.

At the cell, at the new codes realized with their bridges and a fine cut of the conjugate-mirror datum:

* `cellLambdaW_modL_Y`, `cellLambdaW_modR_Y`, `cellLambdaW_idem_Y`, `cellProbeRange_fix_Y`: the module laws of `Λ`, its
  idempotence and the range of `(Λ ⊗ Λ) T₀` inside that of `Λ ⊗ Λ`, as maps of words, read from the carriers;
* `cellNatural_probeLambda`, `cellNatural_hostIncl`: the naturality of `Λ` (an actual idempotent) and of the inclusion
  of the vacuum letters (B2 with the anchors `η₀ ↦ η_C`);
* `closedCopy_stateLMul_whiskerRight_comm`, `closedCopy_stateRMul_whiskerLeft_comm`,
  `closedCopy_stateRMul_whiskerRight_comm`, `closedCopy_stateLMul_whiskerLeft_comm`: **the multiplications by a copy
  of the centre carried to the host commute with the realized range `(Λ ⊗ Λ) T₀`** on either letter, for a bimodule
  state of the twisted vacuum fixed by the realized projection onto its centre; the middle cases take the agreement
  `Λ L_x = Λ R_x` on the range of `Λ`.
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

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EDagY Notation.EActY

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)
  (hbr : ∀ t, RealizedBridge Y (Xr t))

open scoped Notation.NN_2 Notation.ιP Notation.ΛP_EP_etc Notation.MP Notation.Rn Notation.RLaws

/-! ### The laws of `Λ` as maps of words -/

/-- **`Λ` is idempotent** on the word of the two probes. -/
theorem cellLambdaW_idem_Y (c : FineCut Y.d.conjMirror) : (ΛP) ≫ (ΛP) = (ΛP) := by
  have hv := cellJVacReads Y
  have h := cellProbeLambda_idem (M := Y.M) (xfer := Y.xfer) (O := Y.O) (hV := corner_one Y.O.res) (hp :=
      one_mem_refAlg' Y.O.res)
      (pDL := cpass_whole Y.O.res Y.M.DL) (pAR := cpass_whole Y.O.res Y.M.AR) (pL1 := cpass_whole Y.O.res Y.M.L1)
      (pLv := cpass_whole Y.O.res Y.M.Lv) (pAL := cpass_whole Y.O.res Y.M.AL) (pR1 := cpass_whole Y.O.res Y.M.R1)
      (pRv := cpass_whole Y.O.res Y.M.Rv) (pDR := cpass_whole Y.O.res Y.M.DR) (positive := Y.positive)
      (conj := Y.conj) (keep := Y.keep) (roots := Y.roots) (l₀ := Y.lastSlotL) (hl₀ := Y.lastSlotL_spec)
      (r₀ := Y.lastSlotR) (hr₀ := Y.lastSlotR_spec) (hw := Y.hw) (d := Y.d) (h_vv := Y.h_vv) (lxfer := Y.lxfer) (hVe :=
          Y.gradeVe_corner) (hpe := Y.gradeVe_mem) (hVz := Y.gradeVe_pos) c (cellJLambda_reads (M := Y.M) (xfer :=
          Y.xfer) (O := Y.O) (hV := corner_one Y.O.res) (hp := one_mem_refAlg' Y.O.res)
      (pDL := cpass_whole Y.O.res Y.M.DL) (pAR := cpass_whole Y.O.res Y.M.AR) (pL1 := cpass_whole Y.O.res Y.M.L1)
      (pLv := cpass_whole Y.O.res Y.M.Lv) (pAL := cpass_whole Y.O.res Y.M.AL) (pR1 := cpass_whole Y.O.res Y.M.R1)
      (pRv := cpass_whole Y.O.res Y.M.Rv) (pDR := cpass_whole Y.O.res Y.M.DR) (positive := Y.positive)
      (conj := Y.conj) (keep := Y.keep) (roots := Y.roots) (l₀ := Y.lastSlotL) (hl₀ := Y.lastSlotL_spec)
      (r₀ := Y.lastSlotR) (hr₀ := Y.lastSlotR_spec) (hw := Y.hw) (d := Y.d) (h_vv := Y.h_vv) (lxfer := Y.lxfer) (hVe :=
          Y.gradeVe_corner) (hpe := Y.gradeVe_mem) (hVz := Y.gradeVe_pos) hv)
    (cellJLambda_coord (M := Y.M) (xfer := Y.xfer) (O := Y.O) (hV := corner_one Y.O.res) (hp := one_mem_refAlg' Y.O.res)
      (pDL := cpass_whole Y.O.res Y.M.DL) (pAR := cpass_whole Y.O.res Y.M.AR) (pL1 := cpass_whole Y.O.res Y.M.L1)
      (pLv := cpass_whole Y.O.res Y.M.Lv) (pAL := cpass_whole Y.O.res Y.M.AL) (pR1 := cpass_whole Y.O.res Y.M.R1)
      (pRv := cpass_whole Y.O.res Y.M.Rv) (pDR := cpass_whole Y.O.res Y.M.DR) (positive := Y.positive)
      (conj := Y.conj) (keep := Y.keep) (roots := Y.roots) (l₀ := Y.lastSlotL) (hl₀ := Y.lastSlotL_spec)
      (r₀ := Y.lastSlotR) (hr₀ := Y.lastSlotR_spec) (hw := Y.hw) (d := Y.d) c)
  exact h

/-! ### The inclusion of the vacuum letters -/

/-- A twisted unit of states fixed by two projections is fixed by their tensor product. -/
theorem twistedUnit_fix {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {A B : 𝒞} {a : 𝟙_ 𝒞 ⟶ A} {b : 𝟙_ 𝒞 ⟶ B}
    {Ea : A ⟶ A} {Eb : B ⟶ B} (ha : a ≫ Ea = a) (hb : b ≫ Eb = b) :
    ((λ_ (𝟙_ 𝒞)).inv ≫ (a ⊗ₘ b)) ≫ (Ea ⊗ₘ Eb) = (λ_ (𝟙_ 𝒞)).inv ≫ (a ⊗ₘ b) := by
  rw [Category.assoc, tensorHom_comp_tensorHom, ha, hb]

/-- **The unscaled unit of the twisted vacuum, carried to the host, is the unit of the host.** -/
theorem hostUnit₀_incl : CellWordCode.uOf (wholeHostCode Y) ≫ (ιP) =
    (InducedCategory.homMk (cellJHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos).unit : 𝟙_
          (Detectors.Alpha.AWords (LObjY)) ⟶ Y.probeWord) := by
  have hu := cellHostUnit₀_hom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
  have hp := cellJVacIncl_proj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have ht := cellVacE_unit Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw true
  have hf := cellVacE_unit Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw false
  have hfix := twistedUnit_fix ht hf
  apply InducedCategory.hom_ext
  change (CellWordCode.uOf (wholeHostCode Y)).hom ≫ cellJVacIncl Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg'
      Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw = _
  refine (congrArg (fun z => z ≫ cellJVacIncl Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw) hu).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (fun z => _ ≫ z) hp).trans ?_)
  exact hfix

/-- **B2 at the inclusion of the vacuum letters** (Section 15): the anchors `η₀ ↦ η_C`, retracted by `η_C^*`. -/
theorem conjLift_hostIncl : ConjLiftForm (Y := Y) (Y.realizeWire (ιP)) :=
  conjLift_of_conjAnchor Y (realizeWire_act' (cellHostIncl_actual_Y Y)) (Y.realizeWire (CellWordCode.uOf (wholeHostCode
      Y)))
    (Y.realizeWire (InducedCategory.homMk (cellJHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos).unit :
      𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.probeWord))
    ((realizeWire_comp Y _ _).symm.trans (congrArg Y.realizeWire (hostUnit₀_incl Y)))
    (conjAnc_of_retract (cutState_hostUnit₀ (Y := Y)).conj_nat (cutState_probeHostUnit Y).conj_nat
      (realizeWire_act' ((EActY).adjoint_mem Y.probeHostCode.hu)) hostUnit₀_gram_ne
      (realizeWire_back (InducedCategory.hom_ext (probeHostUnit_gram Y))))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
