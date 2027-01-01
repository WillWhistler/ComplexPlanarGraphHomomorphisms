module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJProbeLiteral
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostMulWActual
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPairMid
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitPinK3
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellComm
public import SymPlGH.Evaluation.Odd.Chains.PtReadPairMidConj
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The product of a code on the word of two host letters read at the copied pair (Lemma 15.17)

Lemma 15.17 (the product: the first pair passes the first letter of the second, the
first letters multiply in reversed order and the second letters in order; one position at both ends of a letter),
Section 15 (the probes realized isometrically in their wire twin), Lemma 15.17.

A product `μ` of the word of two host letters with `μ = (R ⊗ R) ≫ pairMidMul r_(J,C) 𝟙 μ_C μ_C` (any range `R`):

* `pairReadAll_probeConjMul`: `μ` reads at the cell as its conjugate on the wire twins of the probe letters;
* `probeConjMul_pairMid`: `c_S² •` that conjugate is `(R̂ ⊗ R̂) ≫ pairMidMul r̂ 𝟙 μ_W μ_W`, with `μ_W` the product of
  the wire twin (`jHostMulW`) and `r̂`, `R̂` the conjugates of `r_(J,C)` and `R`;
* `jHostMulW_cut_fix`: the outputs of `μ_W` lie in the range of the probes, so their reading at the copied pair is fixed
  by the cut of the points returning past the wire twin (the return cut fixes the host range);
* `mulW_jWord_pinForm`: **the product of a code with product `μ` at its opened word, at the copied pair, is in the
  form**: `Σ_(v', w₁) P(w₁, v') μ_W(c | w₁¹, v'¹) μ_W(d | v'², w₁²)` at `t₀`, the premise `hMt` of
  `jHostChartW_carries_of_code`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.Pair3Y Notation.cSY Notation.adjTF

/-! ### The adjoint of the realization of the two probes, letterwise -/

/-- **The adjoint of the realization of the two probe letters in their wire twin, letterwise.** -/
abbrev probeAdjS : XW ⟶ probeLetters := InducedCategory.homMk (adjTF)

/-- The adjoint of the probe inclusion is `probeAdjS`. -/
theorem probeAdjS_eq : (AWY).adjoint (probeIncl Y) = probeAdjS Y :=
  InducedCategory.hom_ext (ReadWords.adjoint_tensorHom' _ _)

/-- The adjoint of the probe inclusion is `adjTF`. -/
theorem adjoint_inclTF : (EDagY).adjoint (inclTF) = (adjTF) := ReadWords.adjoint_tensorHom' _ _

/-- The probe inclusion followed by its adjoint is the identity. -/
theorem probeIncl_adjS : (inclTF) ≫ (adjTF) = 𝟙 _ :=
  tensorHom_retract ((UReal) true).toReal.incl_iso ((UReal) false).toReal.incl_iso

/-- The adjoint probe inclusion is actual. -/
theorem probeAdjS_actual : (adjTF) ∈ (EActY).actual :=
  tensor_actual ((EActY).adjoint_mem ((UReal) true).toReal.incl_actual)
    ((EActY).adjoint_mem ((UReal) false).toReal.incl_actual)

/-! ### A product of the word of two host letters read through the wire twins -/

/-- **A product of the word of two host letters conjugated into the wire twins of its probe letters.** -/
abbrev probeConjMul (mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord) : ((XW) ⊗ (XW)) ⊗ ((XW) ⊗ (XW)) ⟶ (XW) ⊗ (XW) :=
  ((probeAdjS Y ⊗ₘ probeAdjS Y) ⊗ₘ (probeAdjS Y ⊗ₘ probeAdjS Y)) ≫ mu ≫ (probeIncl Y ⊗ₘ probeIncl Y)

/-- The realizations of the two probe letters, four times, followed by the realization of the wire twins: the
realization of two words of two host letters. -/
theorem rincl_probe_quad : (((inclTF) ⊗ₘ (inclTF)) ⊗ₘ ((inclTF) ⊗ₘ (inclTF))) ≫
    (AlphY).rincl (((XW) ⊗ (XW)) ⊗ ((XW) ⊗ (XW))) = (AlphY).rincl (Y.jWord ⊗ Y.jWord) := by
  have h1 : (AlphY).rincl (((XW) ⊗ (XW)) ⊗ ((XW) ⊗ (XW))) =
      ((AlphY).rincl ((XW) ⊗ (XW)) ⊗ₘ (AlphY).rincl ((XW) ⊗ (XW))) ≫
      ((ExtCY).appendIso ((AlphY).rword ((XW) ⊗ (XW))) ((AlphY).rword ((XW) ⊗ (XW)))).inv := rfl
  have h2 : (AlphY).rincl (Y.jWord ⊗ Y.jWord) = ((AlphY).rincl Y.jWord ⊗ₘ (AlphY).rincl Y.jWord) ≫
      ((ExtCY).appendIso ((AlphY).rword ((XW) ⊗ (XW))) ((AlphY).rword ((XW) ⊗ (XW)))).inv := rfl
  have h3 : (((inclTF) ⊗ₘ (inclTF)) ⊗ₘ ((inclTF) ⊗ₘ (inclTF))) ≫
      ((AlphY).rincl ((XW) ⊗ (XW)) ⊗ₘ (AlphY).rincl ((XW) ⊗ (XW))) =
      (AlphY).rincl Y.jWord ⊗ₘ (AlphY).rincl Y.jWord := by
    exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg₂ (· ⊗ₘ ·) (rincl_probe_pair Y) (rincl_probe_pair Y))
  exact (congrArg ((((inclTF) ⊗ₘ (inclTF)) ⊗ₘ ((inclTF) ⊗ₘ (inclTF))) ≫ ·) h1).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((ExtCY).appendIso ((AlphY).rword ((XW) ⊗ (XW)))
      ((AlphY).rword ((XW) ⊗ (XW)))).inv) h3).trans h2.symm))

/-- The adjoint of the realizations of the probe letters, four times, letterwise. -/
theorem adjoint_inclQuad : (EDagY).adjoint (((inclTF) ⊗ₘ (inclTF)) ⊗ₘ ((inclTF) ⊗ₘ (inclTF))) =
    ((adjTF) ⊗ₘ (adjTF)) ⊗ₘ ((adjTF) ⊗ₘ (adjTF)) :=
  adjoint_tensorQuad_of (EDagY) (adjoint_inclTF Y)

/-- **The realization of the conjugate of a product is the realization of the product.** -/
theorem realize_probeConjMul (mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord) :
    (AlphY).realize (probeConjMul Y mu).hom = (AlphY).realize mu.hom := by
  have key : ∀ (Rs : Detectors.Alpha.aread (LObjY) (((XW) ⊗ (XW)) ⊗ ((XW) ⊗ (XW))) ⟶
      (ExtCY).wordObj ((AlphY).rword (((XW) ⊗ (XW)) ⊗ ((XW) ⊗ (XW)))))
      (Rt : Detectors.Alpha.aread (LObjY) ((XW) ⊗ (XW)) ⟶ (ExtCY).wordObj ((AlphY).rword ((XW) ⊗ (XW)))),
      (EDagY).adjoint Rs ≫ ((((adjTF) ⊗ₘ (adjTF)) ⊗ₘ ((adjTF) ⊗ₘ (adjTF))) ≫ mu.hom ≫
        ((inclTF) ⊗ₘ (inclTF))) ≫ Rt =
      (EDagY).adjoint ((((inclTF) ⊗ₘ (inclTF)) ⊗ₘ ((inclTF) ⊗ₘ (inclTF))) ≫ Rs) ≫ mu.hom ≫
        (((inclTF) ⊗ₘ (inclTF)) ≫ Rt) := by
    intro Rs Rt
    exact adjoint_conj_comp (EDagY) (adjoint_inclQuad Y) mu.hom _ Rs Rt
  exact (key ((AlphY).rincl _) ((AlphY).rincl _)).trans
    (congrArg₂ (fun x z => (EDagY).adjoint x ≫ mu.hom ≫ z) (rincl_probe_quad Y) (rincl_probe_pair Y))

/-- **A product of the word of two host letters reads at the cell as its conjugate on the wire twins** (Lemma 15.17). -/
theorem pairReadAll_probeConjMul (mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord) :
    pairReadAll Y (probeConjMul Y mu) = pairReadAll Y mu := by
  unfold pairReadAll cellLastRead
  conv_lhs => rw [realize_probeConjMul Y mu]
  rfl

/-! ### The product on the wire twins -/

/-- **The passage `r_(J,C)` of a pair of host letters through the third letter is actual.** -/
theorem cellJPair3_actual : (Pair3Y) ∈ (EActY).actual := by
  have hi := cellJIncl_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hc : (cellJPass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer).map ∈ (EActY).actual := by
    have hl := fun x l => Detectors.Alpha.DetectorFamily.letters_actual (F :=
      Detectors.Alpha.liftFamily (D := ExtCY) (S := (ExtCY).side) (side := id)
      (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract)
      (cellPDDLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d
      Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)
      (fun k => ((UReal) k).unit_retract)
      (cellPDDLift_fix Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d
      Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)
      (cellHut Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots
      Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)
      (cellPDDLift_anchorLaw Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d
      Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer)) x l
    unfold cellJPass
    exact ChainData.tensorLeft_actual
      (Detectors.cable_actual (hl true (.inr (.inl true))) (hl true (.inr (.inl false))))
      (Detectors.cable_actual (hl false (.inr (.inl true))) (hl false (.inr (.inl false))))
  exact (EActY).comp_mem ((EActY).whiskerRight_mem _ ((EActY).adjoint_mem hi)) ((EActY).comp_mem hc
    ((EActY).whiskerLeft_mem _ hi))

/-- **A range of the word of two host letters conjugated into the wire twins.** -/
abbrev probeConjR (R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord) :
    (XW) ⊗ (XW) ⟶ (XW) ⊗ (XW) :=
  InducedCategory.homMk (((adjTF) ⊗ₘ (adjTF)) ≫ R ≫ ((inclTF) ⊗ₘ (inclTF)))

/-- **The passage `r_(J,C)` conjugated into the wire twins.** -/
abbrev probeConjPair3 : ((XW) ⊗ (XW)) ⊗ (XW) ⟶ (XW) ⊗ ((XW) ⊗ (XW)) :=
  InducedCategory.homMk ((((adjTF) ⊗ₘ (adjTF)) ⊗ₘ (adjTF)) ≫ (Pair3Y) ≫ ((inclTF) ⊗ₘ ((inclTF) ⊗ₘ (inclTF))))

/-- The conjugated probe triple is actual. -/
theorem probeConjPair3_actual : (probeConjPair3 Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (tensor_actual (tensor_actual (probeAdjS_actual Y) (probeAdjS_actual Y)) (probeAdjS_actual Y))
    ((EActY).comp_mem (cellJPair3_actual Y) (tensor_actual (probeIncl_actual Y)
      (tensor_actual (probeIncl_actual Y) (probeIncl_actual Y))))

/-- The probe conjugate of an actual map is actual. -/
theorem probeConjR_actual {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hR : R ∈ (EActY).actual) : (probeConjR Y R).hom ∈ (EActY).actual :=
  (EActY).comp_mem (tensor_actual (probeAdjS_actual Y) (probeAdjS_actual Y))
    ((EActY).comp_mem hR (tensor_actual (probeIncl_actual Y) (probeIncl_actual Y)))

/-- **A product of the word of two host letters, conjugated into the wire twins, is the product of the wire
twins** (Lemma 15.17): for `μ = (R ⊗ R) ≫ pairMidMul r_(J,C) 𝟙 μ_C μ_C`, `c_S² •` its conjugate is `(R̂ ⊗ R̂)` followed
by the product of the conjugated passage and the product `μ_W = (ρ ⊗ ρ) (c_S μ_C) ι` of the wire twin. -/
theorem probeConjMul_pairMid {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
    (R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord)
    (hmu : mu.hom = (R ⊗ₘ R) ≫ pairMidMul (Pair3Y) (𝟙 _) (MuCY) (MuCY)) :
    ((cSY) * (cSY)) • probeConjMul Y mu =
      (probeConjR Y R ⊗ₘ probeConjR Y R) ≫ pairMidMulId (probeConjPair3 Y) Y.jHostMulW Y.jHostMulW := by
  have e := pairMidMul_conj_smul (inclTF) (adjTF) (probeIncl_adjS Y) R (Pair3Y) (MuCY) mu.hom hmu (cSY)
    Y.jHostMulW.hom (jHostMulW_hom Y)
  exact InducedCategory.hom_ext e

/-- **The outputs of the product of the wire twin are in the range of the probes**: `μ_W` absorbs the range
projection `ι ιᴴ`. -/
theorem jHostMulW_range : Y.jHostMulW ≫ probeRange Y = Y.jHostMulW := by
  have e : Y.jHostMulW.hom = (((adjTF) ⊗ₘ (adjTF)) ≫ ((cSY) • (MuCY))) ≫ (inclTF) :=
    (jHostMulW_hom Y).trans (Category.assoc _ _ _).symm
  have h : (inclTF) ≫ (EDagY).adjoint (inclTF) = 𝟙 _ :=
    tensor_isometry (EDagY) ((UReal) true).toReal.incl_iso ((UReal) false).toReal.incl_iso
  exact InducedCategory.hom_ext (comp_range_eq h _ e)

/-- **The return cut fixes the outputs of the product of the wire twin at the copied pair** (Lemma 15.17: one position
at both ends of a letter, on the range of the probes): the premise `hfix` of `rd_pairMidMul_pt_literal`. -/
theorem jHostMulW_cut_fix (c : Fine.wordTy (YB) ((CBaseY) (XW)))
    (z : Fine.wordTy (YB) ((CBaseY) ((XW) ⊗ (XW)))) :
    ∑ c', (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) c c' *
        (cellPtRead Y).rd Y.jHostMulW (cellPairPt S, c') (cellPairPt S, z) =
      (cellPtRead Y).rd Y.jHostMulW (cellPairPt S, c) (cellPairPt S, z) :=
  (cellPtRead Y).rd_fix_of_comp_fix (jHostMulW_actual Y) (probeRange_actual Y) (jHostMulW_range Y) (cellPairPt S)
    (probeRange_cut_fix Y) c z

/-- The cuts of the passage of the copied point through the wire twin sum to the identity. -/
theorem wireTwin_passCut_sum (c c' : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ∑ s, (cellPtRead Y).passCut (XW) s (cellPairPt S) c c' = if c = c' then 1 else 0 :=
  (cellPtRead Y).sum_passCut_of_unitary (cellPairPassMat_unitary Y (XW)) (cellPairPt S) c c'

/-! ### The reading of the product at the copied pair -/

/-- **The reading of a product of the word of two host letters, through the wire twins**: `c_S²` times the
reading of its conjugate is the reading of the product of the wire twins after the conjugated ranges. -/
theorem rd_probeConjMul {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord} (hmuA : mu.hom ∈ (EActY).actual)
    {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord} (hR : R ∈ (EActY).actual)
    (hmu : mu.hom = (R ⊗ₘ R) ≫ pairMidMul (Pair3Y) (𝟙 _) (MuCY) (MuCY))
    (i : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) ((XW) ⊗ (XW))))
    (j : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (((XW) ⊗ (XW)) ⊗ ((XW) ⊗ (XW))))) :
    ((cSY) * (cSY)) * pairReadAll Y (probeConjMul Y mu) i j =
      ((cellPtRead Y).rd (pairMidMulId (probeConjPair3 Y) Y.jHostMulW Y.jHostMulW) *
        (cellPtRead Y).rd (probeConjR Y R ⊗ₘ probeConjR Y R)) i j := by
  have hA := probeAdjS_actual Y
  have hI := probeIncl_actual Y
  have hG : (probeConjMul Y mu).hom ∈ (EActY).actual :=
    (EActY).comp_mem (tensor_actual (tensor_actual hA hA) (tensor_actual hA hA))
      ((EActY).comp_mem hmuA (tensor_actual hI hI))
  have hRR : (probeConjR Y R ⊗ₘ probeConjR Y R).hom ∈ (EActY).actual :=
    tensor_actual (probeConjR_actual Y hR) (probeConjR_actual Y hR)
  have hP : (pairMidMulId (probeConjPair3 Y) Y.jHostMulW Y.jHostMulW).hom ∈ (EActY).actual :=
    (cellPtRead Y).act_pairMidMul (X₁ := XW) (X₂ := XW) (jHostWire_wire Y) (jHostWire_wire Y) (probeConjPair3_actual Y)
      (jHostMulW_actual Y) (jHostMulW_actual Y)
  have e := probeConjMul_pairMid Y R hmu
  have hcg : (((cSY) * (cSY)) • probeConjMul Y mu).hom ∈ (EActY).actual :=
    (congrArg (fun g => g.hom ∈ (EActY).actual) e).mpr ((EActY).comp_mem hRR hP)
  have h1 := pairReadAll_smul Y hG hcg i j
  have h2 := congrArg (fun g => pairReadAll Y g i j) e
  have h3 := congrFun (congrFun ((cellPtRead Y).rd_comp (f := probeConjR Y R ⊗ₘ probeConjR Y R) hRR hP) i) j
  exact h1.symm.trans (h2.trans h3)

/-- The product of a code of the cell at its opened word: the reading of its product against the merged pins. -/
theorem CellWordCode.mulW_eq_pinMerge {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
    (x : openedIdx S (keptWord Y U)) (g : openedIdx S (keptWord Y U) × openedIdx S (keptWord Y U)) :
    K.mulW x g = K.a * ∑ y, K.rhatMul x y * pinMerge S (keptWord Y U) y g := by
  have hcp : SymPlGH.Record.Direct.copyProduct (oneSlotPt S) = pinMul S := by
    ext p r
    simp only [SymPlGH.Record.Direct.copyProduct, pinMul, Matrix.of_apply, Prod.ext_iff]
  unfold CellWordCode.mulW
  rw [hcp, Matrix.mul_assoc]
  rw [show (pinMul S ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U))
      (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U)) ℂ)) *
      baseChange S (keptWord Y U) (keptWord Y U) = pinMerge S (keptWord Y U) from rfl]
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]

/-- The reading of the product of a code of the cell in the coordinates of its opened word. -/
theorem CellWordCode.rhatMul_apply {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
    (x : openedIdx S (keptWord Y U))
    (y : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U))) :
    K.rhatMul x y = pairReadAll Y mu (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)) x)
      (y.1, (cellAppendEquiv Y U U).symm (cellKeptEquiv Y U y.2.1, cellKeptEquiv Y U y.2.2)) := rfl

/-! ### The product of a code on the word of two host letters in the form -/

include Y in
/-- The square of the chart scale is nonzero. -/
theorem chartScale_sq_ne_zero : (cSY) * (cSY) ≠ 0 := by
  obtain ⟨t, ht, he⟩ := chartScale_inv_field Y
  have h : (cSY)⁻¹ ≠ 0 := he ▸ (map_ne_zero _).2 ht
  have h' : (cSY) ≠ 0 := fun h0 => h (by rw [h0, _root_.inv_zero])
  exact mul_ne_zero h' h'

/-- **The conjugated ranges followed by the merged pins of the opened word**: the matrix `N` read after the product
(2) of the wire twins. -/
def jMulPinN (R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord) :
    Matrix ((cellPtRead Y).pairRow (XW) (XW))
      (openedIdx S (keptWord Y Y.jWord) × openedIdx S (keptWord Y Y.jWord)) ℂ :=
  fun z g => ∑ y : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y Y.jWord) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y Y.jWord)),
    (cellPtRead Y).rd (probeConjR Y R ⊗ₘ probeConjR Y R) z
      (y.1, (cellAppendEquiv Y Y.jWord Y.jWord).symm (cellKeptEquiv Y Y.jWord y.2.1, cellKeptEquiv Y Y.jWord y.2.2)) *
    pinMerge S (keptWord Y Y.jWord) y g

/-- **The passage `P` of the form of the product of a code on the word of two host letters**: the conjugated
passage `r_(J,C)` at the copied pair, followed by the conjugated ranges and the merged pins, scaled by `a c_S⁻²`. -/
def jMulPass {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord} (K : CellWordCode Y Y.jWord e mu u)
    (R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) :
    Matrix ((oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)))) ×
        (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)))))
      ((oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)))) ×
        (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))))) ℂ :=
  fun p g => K.a * ((cSY) * (cSY))⁻¹ * (cellPtRead Y).pairMidPass (probeConjPair3 Y) (jMulPinN Y R) (cellPairPt S)
    p.1.2 p.2.2 ((cellPinProdE Y hw).symm g.1, (cellPinProdE Y hw).symm g.2)

set_option maxHeartbeats 400000 in
/-- **The product of a code on the word of two host letters, at the copied pair of its opened word, is in the form
(2)** (Lemma 15.17): for a product `μ = (R ⊗ R) ≫ pairMidMul r_(J,C) 𝟙 μ_C μ_C`,
`μ(t₀, c, d | v, w) = Σ_(v', w₁) P(w₁, v')(v, w) [v'₀ = t₀] [w₁₀ = t₀] μ_W(c | w₁¹, v'¹) μ_W(d | v'², w₁²)`, the
first pair passing the first letter of the second, the first letters multiplied in reversed order and the second
letters in order, all at `t₀`: the return cut of `t₀` through the first output letter fixes the outputs of `μ_W`.
This is the premise `hMt` of `jHostChartW_carries_of_code`. -/
theorem mulW_jWord_pinForm {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord} (K : CellWordCode Y Y.jWord e mu u)
    {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord} (hR : R ∈ (EActY).actual)
    (hmu : mu.hom = (R ⊗ₘ R) ≫ pairMidMul (Pair3Y) (𝟙 _) (MuCY) (MuCY))
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (c d : Fine.wordTy (YB) ((CBaseY) (XW)))
    (v w : oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)))) :
    K.mulW ((cellPinProdE Y hw).symm (cellPairPt S, (c, d)))
        ((cellPinProdE Y hw).symm v, (cellPinProdE Y hw).symm w) =
      ∑ v' : oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))),
        ∑ w₁ : oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))),
        jMulPass Y K R hw (w₁, v') (v, w) * ((if v'.1 = cellPairPt S then 1 else 0) *
        (if w₁.1 = cellPairPt S then 1 else 0) * jHostMulRd Y c (w₁.2.1, v'.2.1) *
          jHostMulRd Y d (v'.2.2, w₁.2.2)) := by
  have hc0 := chartScale_sq_ne_zero Y
  set g := ((cellPinProdE Y hw).symm v, (cellPinProdE Y hw).symm w) with hg
  have h1 : ∀ y, K.rhatMul ((cellPinProdE Y hw).symm (cellPairPt S, (c, d))) y =
      pairReadAll Y (probeConjMul Y mu) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) c d)
        (y.1, (cellAppendEquiv Y Y.jWord Y.jWord).symm (cellKeptEquiv Y Y.jWord y.2.1,
          cellKeptEquiv Y Y.jWord y.2.2)) := by
    intro y
    rw [CellWordCode.rhatMul_apply Y K, jWord_prodE_coord Y hw]
    exact (congrFun (congrFun (pairReadAll_probeConjMul Y mu) _) _).symm
  have h2 := fun y : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y Y.jWord) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y Y.jWord)) =>
    rd_probeConjMul Y K.hmu hR hmu (cellPairPt S, (cellPtRead Y).pt (XW) (XW) c d)
      (y.1, (cellAppendEquiv Y Y.jWord Y.jWord).symm (cellKeptEquiv Y Y.jWord y.2.1, cellKeptEquiv Y Y.jWord y.2.2))
  have hN : ((cellPtRead Y).rd (pairMidMulId (probeConjPair3 Y) Y.jHostMulW Y.jHostMulW) * jMulPinN Y R)
      (cellPairPt S, (cellPtRead Y).pt (XW) (XW) c d) g =
      ∑ y, ((cellPtRead Y).rd (pairMidMulId (probeConjPair3 Y) Y.jHostMulW Y.jHostMulW) *
        (cellPtRead Y).rd (probeConjR Y R ⊗ₘ probeConjR Y R)) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) c d)
          (y.1, (cellAppendEquiv Y Y.jWord Y.jWord).symm (cellKeptEquiv Y Y.jWord y.2.1,
            cellKeptEquiv Y Y.jWord y.2.2)) * pinMerge S (keptWord Y Y.jWord) y g := by
    simp only [Matrix.mul_apply, jMulPinN, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have hL := (cellPtRead Y).rd_pairMidMul_mul_pt_literal (X₁ := XW) (X₂ := XW) (jHostWire_wire Y)
    (jHostWire_wire Y) (probeConjPair3_actual Y) (jHostMulW_actual Y) (jHostMulW_actual Y) (cellPairPt S)
    (wireTwin_passCut_sum Y) (jHostMulW_cut_fix Y) (jMulPinN Y R) c d g
  have s1 := CellWordCode.mulW_eq_pinMerge Y K ((cellPinProdE Y hw).symm (cellPairPt S, (c, d))) g
  have s2 : ∑ y, K.rhatMul ((cellPinProdE Y hw).symm (cellPairPt S, (c, d))) y *
      pinMerge S (keptWord Y Y.jWord) y g = ((cSY) * (cSY))⁻¹ *
      ∑ y, ((cellPtRead Y).rd (pairMidMulId (probeConjPair3 Y) Y.jHostMulW Y.jHostMulW) *
        (cellPtRead Y).rd (probeConjR Y R ⊗ₘ probeConjR Y R)) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) c d)
          (y.1, (cellAppendEquiv Y Y.jWord Y.jWord).symm (cellKeptEquiv Y Y.jWord y.2.1,
            cellKeptEquiv Y Y.jWord y.2.2)) * pinMerge S (keptWord Y Y.jWord) y g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact (congrArg (· * pinMerge S (keptWord Y Y.jWord) y g) (h1 y)).trans
      ((inv_mul_cancel_left₀ hc0 _).symm.trans (congrArg (((cSY) * (cSY))⁻¹ * ·)
        ((mul_assoc _ _ _).symm.trans (congrArg (· * pinMerge S (keptWord Y Y.jWord) y g) (h2 y)))))
  have hL' : ((cellPtRead Y).rd (pairMidMulId (probeConjPair3 Y) Y.jHostMulW Y.jHostMulW) * jMulPinN Y R)
        (cellPairPt S, (cellPtRead Y).pt (XW) (XW) c d) g =
      ∑ w₁ : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW), ∑ v' : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW),
          (cellPtRead Y).pairMidPass (probeConjPair3 Y) (jMulPinN Y R) (cellPairPt S) w₁ v' g *
            ((cellPtRead Y).rd Y.jHostMulW (cellPairPt S, c) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) w₁.1 v'.1) *
              (cellPtRead Y).rd Y.jHostMulW (cellPairPt S, d)
                (cellPairPt S, (cellPtRead Y).pt (XW) (XW) v'.2 w₁.2)) := by
    convert hL using 3
  have s4 := sum_pin_ite (cellPairPt S) (fun w₁ v' => jMulPass Y K R hw (w₁, v') (v, w))
    (fun a b => jHostMulRd Y c (a.1, b.1)) (fun a b => jHostMulRd Y d (b.2, a.2))
  refine s1.trans ((congrArg (K.a * ·) ((s2.trans (congrArg (((cSY) * (cSY))⁻¹ * ·) hN.symm)).trans
    (congrArg (((cSY) * (cSY))⁻¹ * ·) hL'))).trans ?_)
  have s5 : ∑ v' : oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))),
      ∑ w₁ : oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))),
        jMulPass Y K R hw (w₁, v') (v, w) * ((if v'.1 = cellPairPt S then 1 else 0) *
        (if w₁.1 = cellPairPt S then 1 else 0) * jHostMulRd Y c (w₁.2.1, v'.2.1) * jHostMulRd Y d (v'.2.2, w₁.2.2)) =
      ∑ w₁ : Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)),
        ∑ v' : Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)),
          jMulPass Y K R hw ((cellPairPt S, w₁), (cellPairPt S, v')) (v, w) *
            (jHostMulRd Y c (w₁.1, v'.1) * jHostMulRd Y d (v'.2, w₁.2)) := s4
  refine Eq.trans ?_ s5.symm
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun w₁ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v' => ?_
  simp only [jMulPass, hg, Equiv.refl_apply]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc]
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
